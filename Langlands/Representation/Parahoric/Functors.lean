import Langlands.Representation.Parahoric.Average
import Langlands.Representation.Smooth.Transfer.PullbackProof
import Langlands.Representation.Smooth.SmoothPart.Definitions
import Mathlib.RepresentationTheory.Coinduced

/-! # Ordered image functors for smooth compact representations -/

noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Parahoric

open CategoryTheory SmoothRep

universe u

/-- Smooth representations in the same universe as the group. -/
abbrev S (G : Type u) [Group G] [TopologicalSpace G] := SmoothRep.{0,u,u} ℂ G

variable {G L : Type u} [Group G] [Group L] [TopologicalSpace G] [TopologicalSpace L]

/-- Pullback of smooth actions, used both for restriction and inflation. -/
def pull (ι : L →* G) (hι : Continuous ι) : S G ⥤ S L where
  obj N := SmoothRep.of (N.representation.comp ι) (isSmooth_comp ι hι N.isSmooth)
  map f := ofHom { toLinearMap := (hom f).toLinearMap
                   isIntertwining' l := (hom f).isIntertwining' (ι l) }
  map_id _ := rfl
  map_comp _ _ := rfl

theorem hom_ext {N N' : S G} {f g : N ⟶ N'} (h : ∀ x, hom f x = hom g x) : f = g := by
  have e : hom f = hom g := _root_.Representation.IntertwiningMap.ext (LinearMap.ext h)
  exact congrArg ofHom e

section Image
variable {C : Type*} [Category* C] {F : C ⥤ S G} (T : F ⟶ F)

/-- Functorial image on actual submodules. -/
def imFunctor : C ⥤ S G where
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

/-- Data for the two operators. In an Iwahori decomposition `ι` is the
embedding of the middle factor. -/
structure Pair (ι : L →* G) where
  U : Subgroup G
  V : Subgroup G
  cont : Continuous ι
  normU : ∀ l, ι l ∈ Subgroup.normalizer (U : Set G)
  normV : ∀ l, ι l ∈ Subgroup.normalizer (V : Set G)

variable [IsTopologicalGroup G] [CompactSpace G] {ι : L →* G}

namespace Pair
variable (D : Pair ι)

/-- Ordered action, first averaging over `V`, then over `U`. -/
def op (N : S G) : (pull ι D.cont).obj N ⟶ (pull ι D.cont).obj N := ofHom
  { toLinearMap := (avg N D.U).comp (avg N D.V)
    isIntertwining' l := LinearMap.ext fun x => by
      change avg N D.U (avg N D.V (N.representation (ι l) x)) = N.representation (ι l) _
      rw [avg_normalizer N _ (D.normV l), avg_normalizer N _ (D.normU l)]
      rfl }

/-- Naturality on the ambient restriction functor. -/
def ordered : pull ι D.cont ⟶ pull ι D.cont where
  app := D.op
  naturality {N N'} f := hom_ext fun x => by
    change avg N' D.U (avg N' D.V (hom f x)) = hom f (avg N D.U (avg N D.V x))
    rw [avg_natural D.U (hom f), avg_natural D.V (hom f)]

/-- Parahoric restriction. -/
def res : S G ⥤ S L := imFunctor D.ordered

/-- Map onto parahoric restriction, with the ordered product normalization. -/
abbrev project (N : S G) := onto D.ordered N

theorem project_surjective (N : S G) : Function.Surjective (hom (D.project N)) :=
  onto_surjective D.ordered N

theorem project_val (N : S G) (x : N) :
    (hom (D.project N) x).val = avg N D.U (avg N D.V x) := rfl

theorem res_fixed (N : S G) (x : D.res.obj N) {g : G} (hg : g ∈ D.U) :
    N.representation g x.val = x.val := by
  obtain ⟨y, rfl⟩ := D.project_surjective N x
  exact avg_fixed N _ hg _

theorem res_image (N : S G) (x : N) :
    (∃ y : D.res.obj N, y.val = x) ↔
      ∃ z ∈ fixedVectors N.representation D.V, avg N D.U z = x := by
  rw [← avg_range]
  constructor
  · rintro ⟨y,rfl⟩
    obtain ⟨z,rfl⟩ := D.project_surjective N y
    exact ⟨_, ⟨z,rfl⟩, rfl⟩
  · rintro ⟨_,⟨z,rfl⟩,rfl⟩
    exact ⟨hom (D.project N) z, rfl⟩

theorem res_finite (N : S G) [FiniteDimensional ℂ N] : FiniteDimensional ℂ (D.res.obj N) :=
  Module.Finite.of_surjective (M := (N : Type u)) (hom (D.project N)).toLinearMap (D.project_surjective N)

theorem project_finite [Fintype D.U] [Fintype D.V] (N : S G) (x : N) :
    (hom (D.project N) x).val = (Fintype.card D.U : ℂ)⁻¹ • ∑ u : D.U,
      N.representation u.val ((Fintype.card D.V : ℂ)⁻¹ • ∑ v : D.V, N.representation v.val x) := by
  rw [project_val, avg_finite, avg_finite]

end Pair

/-- Smooth coinduction along the middle homomorphism. -/
def functions (ι : L →* G) : S L ⥤ S G where
  obj M := SmoothRep.of (smoothPart (_root_.Representation.coind ι M.representation)) (by
    intro f
    obtain ⟨K,hK⟩ := f.property
    exact ⟨K, fun k => Subtype.ext (hK k)⟩)
  map f := ofHom (smoothMap (_root_.Representation.coindMap ι (hom f)))
  map_id _ := hom_ext fun _ => rfl
  map_comp _ _ := hom_ext fun _ => rfl

/-- Evaluation in the smooth coinduced space. -/
def ev (ι : L →* G) (M : S L) (g : G) : (functions ι).obj M →ₗ[ℂ] M where
  toFun f := f.val.val g
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

omit [CompactSpace G] in
theorem ev_action (ι : L →* G) (M : S L) (g h : G) (f : (functions ι).obj M) :
    ev ι M h (((functions ι).obj M).representation g f) = ev ι M (h * g) f := rfl

omit [CompactSpace G] in
theorem ev_ext {M : S L} {f f' : (functions ι).obj M}
    (h : ∀ g, ev ι M g f = ev ι M g f') : f = f' := Subtype.ext (Subtype.ext (funext h))

/-- Ordinary smooth Frobenius map into functions. -/
def coeff {N : S G} {M : S L} {hι : Continuous ι} (a : (pull ι hι).obj N ⟶ M) :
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
def atOne (ι : L →* G) (hι : Continuous ι) (M : S L) :
    (pull ι hι).obj ((functions ι).obj M) ⟶ M := ofHom
  { toLinearMap := ev ι M 1
    isIntertwining' l := LinearMap.ext fun f => by
      change f.val.val (1 * ι l) = M.representation l (f.val.val 1)
      simpa only [one_mul, mul_one] using f.val.property l 1 }

namespace Pair
variable (D : Pair ι)

/-- The averaging map on functions, the mate of `ordered`. -/
def standard : functions ι ⟶ functions ι where
  app M := coeff (D.op ((functions ι).obj M) ≫ atOne ι D.cont M)
  naturality {M M'} f := hom_ext fun x => ev_ext fun g => by
    let F := functions ι
    let y := (F.obj M).representation g x
    change ev ι M' 1 (avg (F.obj M') D.U (avg (F.obj M') D.V
      ((F.obj M').representation g (hom (F.map f) x)))) =
        ev ι M' 1 (hom (F.map f) (avg (F.obj M) D.U (avg (F.obj M) D.V y)))
    rw [← (hom (F.map f)).isIntertwining, avg_natural D.U (hom (F.map f)),
      avg_natural D.V (hom (F.map f))]

/-- Parahoric induction as the image of the standard intertwiner. -/
def ind : S L ⥤ S G := imFunctor D.standard

theorem standard_apply (M : S L) (f : (functions ι).obj M) (g : G) :
    ev ι M g (hom (D.standard.app M) f) = ev ι M 1
      (avg ((functions ι).obj M) D.U (avg ((functions ι).obj M) D.V
        (((functions ι).obj M).representation g f))) := rfl

theorem standard_finite [Fintype D.U] [Fintype D.V] (M : S L)
    (f : (functions ι).obj M) (g : G) :
    ev ι M g (hom (D.standard.app M) f) = (Fintype.card D.U : ℂ)⁻¹ • ∑ u : D.U,
      (Fintype.card D.V : ℂ)⁻¹ • ∑ v : D.V, ev ι M (u.val * v.val * g) f := by
  simp only [standard_apply, avg_finite, map_smul, map_sum, ev_action, one_mul, mul_assoc, ← Finset.smul_sum]
  rw [Finset.sum_comm, smul_comm]

theorem ind_leftV (M : S L) (f : D.ind.obj M) {v : G} (hv : v ∈ D.V) (g : G) :
    ev ι M (v * g) f.val = ev ι M g f.val := by
  obtain ⟨y,rfl⟩ := onto_surjective D.standard M f
  change ev ι M (v * g) (hom (D.standard.app M) y) = ev ι M g (hom (D.standard.app M) y)
  rw [standard_apply, standard_apply, map_mul, Module.End.mul_apply, avg_apply _ D.V hv]

end Pair
end Langlands.Parahoric
