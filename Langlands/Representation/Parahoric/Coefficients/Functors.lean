import Langlands.Representation.Parahoric.Coefficients.Average
import Mathlib.RepresentationTheory.Coinduced

/-! # Ordered image functors over fields of invertible pro-order -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
namespace Langlands.Parahoric.Coefficients

open CategoryTheory SmoothRep Compact
universe u v

variable {k : Type v} [Field k] {G L : Type u} [Group G] [Group L]
  [TopologicalSpace G] [TopologicalSpace L]

/-- Pullback of smooth actions, used both for restriction and inflation. -/
def pull (ι : L →* G) (hι : Continuous ι) : S k G ⥤ S k L where
  obj N := SmoothRep.of (N.representation.comp ι) (isSmooth_comp ι hι N.isSmooth)
  map f := ofHom { toLinearMap := (hom f).toLinearMap
                   isIntertwining' l := (hom f).isIntertwining' (ι l) }
  map_id _ := rfl
  map_comp _ _ := rfl

theorem hom_ext {N N' : S k G} {f g : N ⟶ N'} (h : ∀ x, hom f x = hom g x) : f = g := by
  have e : hom f = hom g := _root_.Representation.IntertwiningMap.ext (LinearMap.ext h)
  exact congrArg ofHom e

section Image
variable {C : Type*} [Category* C] {F : C ⥤ S k G} (T : F ⟶ F)

/-- Functorial image on actual submodules. -/
def imFunctor : C ⥤ S k G where
  obj X := SmoothRep.image (T.app X)
  map {X Y} f := ofHom
    { toLinearMap := ((hom (F.map f)).toLinearMap.comp (hom (T.app X)).range.toSubmodule.subtype).codRestrict
        (hom (T.app Y)).range.toSubmodule (by
          rintro ⟨_, x, rfl⟩
          refine ⟨hom (F.map f) x, ?_⟩
          exact congrArg (fun k => hom k x) (T.naturality f))
      isIntertwining' g := LinearMap.ext fun x => Subtype.ext
        ((hom (F.map f)).isIntertwining _ _ g x.val) }
  map_id X := hom_ext fun x => Subtype.ext (congrArg (fun k => hom k x.val) (F.map_id X))
  map_comp f g := hom_ext fun x => Subtype.ext
    (congrArg (fun k => hom k x.val) (F.map_comp f g))

/-- The surjection onto the image. -/
def onto (X : C) : F.obj X ⟶ (imFunctor T).obj X := ofHom
  { toLinearMap := (hom (T.app X)).toLinearMap.rangeRestrict
    isIntertwining' g := LinearMap.ext fun x => Subtype.ext
      ((hom (T.app X)).isIntertwining _ _ g x) }

theorem onto_surjective (X : C) : Function.Surjective (hom (onto T X)) :=
  by
    rintro ⟨_,x,rfl⟩
    exact ⟨x,rfl⟩

end Image

variable [IsTopologicalGroup G] [CompactSpace G] {ι : L →* G}

section Restriction
variable [T2Space G] [TotallyDisconnectedSpace G] (D : Pair ι) (hG : InvertibleProOrder k G)

/-- Ordered action, first averaging over `V`, then over `U`. -/
def op (N : S k G) : (pull ι D.cont).obj N ⟶ (pull ι D.cont).obj N := ofHom
  { toLinearMap := (avg hG N D.U).comp (avg hG N D.V)
    isIntertwining' l := LinearMap.ext fun x => by
      change avg hG N D.U (avg hG N D.V (N.representation (ι l) x)) = N.representation (ι l) _
      rw [avg_normalizer hG N _ (D.normV l), avg_normalizer hG N _ (D.normU l)]
      rfl }

/-- Naturality on the ambient restriction functor. -/
def ordered : pull (k := k) ι D.cont ⟶ pull (k := k) ι D.cont where
  app := op D hG
  naturality {N N'} f := hom_ext fun x => by
    change avg hG N' D.U (avg hG N' D.V (hom f x)) = hom f (avg hG N D.U (avg hG N D.V x))
    rw [avg_natural hG D.U (hom f), avg_natural hG D.V (hom f)]

/-- Parahoric restriction. -/
def res : S k G ⥤ S k L := imFunctor (ordered D hG)

/-- Map onto parahoric restriction, with the ordered product normalization. -/
abbrev project (N : S k G) := onto (ordered D hG) N

theorem project_surjective (N : S k G) : Function.Surjective (hom (project D hG N)) :=
  onto_surjective (ordered D hG) N

theorem project_val (N : S k G) (x : N) :
    (hom (project D hG N) x).val = avg hG N D.U (avg hG N D.V x) := rfl

theorem res_fixed (N : S k G) (x : (res D hG).obj N) {g : G} (hg : g ∈ D.U) :
    N.representation g x.val = x.val := by
  obtain ⟨y, rfl⟩ := project_surjective D hG N x
  exact avg_fixed hG N _ hg _

theorem res_image (N : S k G) (x : N) :
    (∃ y : (res D hG).obj N, y.val = x) ↔
      ∃ z ∈ fixedVectors N.representation D.V, avg hG N D.U z = x := by
  rw [← avg_range hG]
  constructor
  · rintro ⟨y,rfl⟩
    obtain ⟨z,rfl⟩ := project_surjective D hG N y
    exact ⟨_, ⟨z,rfl⟩, rfl⟩
  · rintro ⟨_,⟨z,rfl⟩,rfl⟩
    exact ⟨hom (project D hG N) z, rfl⟩

theorem res_finite (N : S k G) [FiniteDimensional k N] : FiniteDimensional k ((res D hG).obj N) :=
  Module.Finite.of_surjective (M := (N : Type (max u v))) (hom (project D hG N)).toLinearMap (project_surjective D hG N)

theorem project_finite [Fintype D.U] [Fintype D.V] (N : S k G) (x : N) :
    (hom (project D hG N) x).val = (Fintype.card D.U : k)⁻¹ • ∑ u : D.U,
      N.representation u.val ((Fintype.card D.V : k)⁻¹ • ∑ v : D.V, N.representation v.val x) := by
  rw [project_val, avg_finite, avg_finite]

end Restriction

/-- Smooth coinduction along the middle homomorphism. -/
def functions (ι : L →* G) : S k L ⥤ S k G where
  obj M := SmoothRep.of (smoothPart (_root_.Representation.coind ι M.representation)) (by
    intro f
    obtain ⟨K,hK⟩ := f.property
    exact ⟨K, fun k => Subtype.ext (hK k)⟩)
  map f := ofHom (smoothMap (_root_.Representation.coindMap ι (hom f)))
  map_id _ := hom_ext fun _ => rfl
  map_comp _ _ := hom_ext fun _ => rfl

/-- Evaluation in the smooth coinduced space. -/
def ev (ι : L →* G) (M : S k L) (g : G) : (functions ι).obj M →ₗ[k] M where
  toFun f := f.val.val g
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

omit [CompactSpace G] in
theorem ev_action (ι : L →* G) (M : S k L) (g h : G) (f : (functions ι).obj M) :
    ev ι M h (((functions ι).obj M).representation g f) = ev ι M (h * g) f := rfl

omit [CompactSpace G] in
theorem ev_ext {M : S k L} {f f' : (functions ι).obj M}
    (h : ∀ g, ev ι M g f = ev ι M g f') : f = f' := Subtype.ext (Subtype.ext (funext h))

/-- Ordinary smooth Frobenius map into functions. -/
def coeff {N : S k G} {M : S k L} {hι : Continuous ι} (a : (pull ι hι).obj N ⟶ M) :
    N ⟶ (functions ι).obj M := ofHom (smoothLift N.isSmooth
  { toFun := fun x => ⟨fun g => hom a (N.representation g x), by
      intro l g
      dsimp only
      rw [map_mul, Module.End.mul_apply]
      exact (hom a).isIntertwining _ _ l _⟩
    map_add' := fun x y => Subtype.ext (funext fun g => by
      change hom a (N.representation g (x + y)) = hom a (N.representation g x) + hom a (N.representation g y)
      rw [map_add, map_add])
    map_smul' := fun c x => Subtype.ext (funext fun g => by
      change hom a (N.representation g (c • x)) = c • hom a (N.representation g x)
      rw [map_smul, map_smul])
    isIntertwining' := fun g => LinearMap.ext fun x => Subtype.ext (funext fun h => by
      change hom a (N.representation h (N.representation g x)) = hom a (N.representation (h * g) x)
      rw [map_mul, Module.End.mul_apply]) })

/-- Evaluation at the identity as a middle-group map. -/
def atOne (ι : L →* G) (hι : Continuous ι) (M : S k L) :
    (pull ι hι).obj ((functions ι).obj M) ⟶ M := ofHom
  { toLinearMap := ev ι M 1
    isIntertwining' l := LinearMap.ext fun f => by
      change f.val.val (1 * ι l) = M.representation l (f.val.val 1)
      simpa only [one_mul, mul_one] using f.val.property l 1 }

variable [T2Space G] [TotallyDisconnectedSpace G] (D : Pair ι) (hG : InvertibleProOrder k G)

/-- The averaging map on functions, the mate of `ordered`. -/
def standard : functions (k := k) ι ⟶ functions (k := k) ι where
  app M := coeff (op D hG ((functions ι).obj M) ≫ atOne ι D.cont M)
  naturality {M M'} f := hom_ext fun x => ev_ext fun g => by
    let F := functions (k := k) ι
    let y := (F.obj M).representation g x
    change ev ι M' 1 (avg hG (F.obj M') D.U (avg hG (F.obj M') D.V
      ((F.obj M').representation g (hom (F.map f) x)))) =
        ev ι M' 1 (hom (F.map f) (avg hG (F.obj M) D.U (avg hG (F.obj M) D.V y)))
    rw [← (hom (F.map f)).isIntertwining, avg_natural hG D.U (hom (F.map f)),
      avg_natural hG D.V (hom (F.map f))]

/-- Parahoric induction as the image of the standard intertwiner. -/
def ind : S k L ⥤ S k G := imFunctor (standard D hG)

theorem standard_apply (M : S k L) (f : (functions ι).obj M) (g : G) :
    ev ι M g (hom ((standard D hG).app M) f) = ev ι M 1
      (avg hG ((functions ι).obj M) D.U (avg hG ((functions ι).obj M) D.V
        (((functions ι).obj M).representation g f))) := rfl

theorem standard_finite [Fintype D.U] [Fintype D.V] (M : S k L)
    (f : (functions ι).obj M) (g : G) :
    ev ι M g (hom ((standard D hG).app M) f) = (Fintype.card D.U : k)⁻¹ • ∑ u : D.U,
      (Fintype.card D.V : k)⁻¹ • ∑ v : D.V, ev ι M (u.val * v.val * g) f := by
  simp only [standard_apply, avg_finite, map_smul, map_sum, ev_action, one_mul, mul_assoc, ← Finset.smul_sum]
  rw [Finset.sum_comm, smul_comm]

theorem ind_leftV (M : S k L) (f : (ind D hG).obj M) {v : G} (hv : v ∈ D.V) (g : G) :
    ev ι M (v * g) f.val = ev ι M g f.val := by
  obtain ⟨y,rfl⟩ := onto_surjective (standard D hG) M f
  change ev ι M (v * g) (hom ((standard D hG).app M) y) = ev ι M g (hom ((standard D hG).app M) y)
  rw [standard_apply, standard_apply, map_mul, Module.End.mul_apply, avg_apply hG _ D.V hv]

/-- Restriction acts on image subspaces by the original intertwiner. -/
theorem res_map_val {N N' : S k G} (f : N ⟶ N') (x : (res D hG).obj N) :
    (hom ((res D hG).map f) x).val = hom f x.val := rfl

/-- Induction acts by postcomposition on inducing functions. -/
theorem ind_map_apply {M M' : S k L} (a : M ⟶ M') (f : (ind D hG).obj M) (g : G) :
    ev ι M' g (hom ((ind D hG).map a) f).val = hom a (ev ι M g f.val) := rfl

variable {N N' : S k G} {M : S k L}

theorem project_natural (f : N ⟶ N') (x : N) :
    hom (project D hG N') (hom f x) = hom ((res D hG).map f) (hom (project D hG N) x) := by
  apply Subtype.ext
  change avg hG N' D.U (avg hG N' D.V (hom f x)) = hom f (avg hG N D.U (avg hG N D.V x))
  rw [avg_natural hG D.U (hom f), avg_natural hG D.V (hom f)]

theorem standard_natural (b : N ⟶ (functions ι).obj M) (x : N) (g : G) :
    ev ι M g (hom ((standard D hG).app M) (hom b x)) =
      ev ι M 1 (hom b (hom (project D hG N) (N.representation g x)).val) := by
  rw [standard_apply D hG, ← (hom b).isIntertwining, ← avg_natural hG D.V (hom b),
    ← avg_natural hG D.U (hom b), project_val]

end Langlands.Parahoric.Coefficients
