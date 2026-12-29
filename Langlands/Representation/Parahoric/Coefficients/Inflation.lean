import Mathlib.Topology.Baire.LocallyCompactRegular
import Mathlib.Topology.Algebra.Group.OpenMapping
import Langlands.Representation.Parahoric.Coefficients.Functors
import Langlands.Representation.Parahoric.Coefficients.Quotient

/-! # Parahoric functors and inflation

Parahoric restriction commutes with pullback along morphisms of pairs. For
induction the ambient map must be surjective and both pairs must satisfy
`Pair.IsProduct` (closed averaging subgroups and bijective multiplication).
Compare Crisp–Meir–Onn, Theorem 2.15(5). -/

noncomputable section
set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Parahoric.Coefficients

open CategoryTheory SmoothRep

universe u v
open Compact
variable {k : Type v} [Field k]

variable {G H L L' : Type u} [Group G] [Group H] [Group L] [Group L']
  [TopologicalSpace G] [TopologicalSpace H] [TopologicalSpace L] [TopologicalSpace L']
  [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]
  [IsTopologicalGroup H] [CompactSpace H] [T2Space H] [TotallyDisconnectedSpace H]

/-- Averages on a pulled-back representation are averages over the image subgroup. -/
theorem avg_pull (hG : InvertibleProOrder k G) (hH : InvertibleProOrder k H)
    (q : G →* H) (hq : Continuous q) (N : S k H) (A : Subgroup G) (x : N) :
    avg hG ((pull q hq).obj N) A x = avg hH N (A.map q) x :=
  avg_transport hG hH ((pull q hq).obj N) A N (A.map q) q rfl LinearMap.id (fun _ _ => rfl) x

/-- Averages over a subgroup and over a normal subgroup commute. -/
theorem avg_comm_of_normal (hG : InvertibleProOrder k G)
    (N : S k G) (V K : Subgroup G) [K.Normal] (x : N) :
    avg hG N V (avg hG N K x) = avg hG N K (avg hG N V x) := by
  rw [avg_product hG N V K (V ⊔ K) le_sup_left le_sup_right (fun g hg => by
      rw [← SetLike.mem_coe, Subgroup.mul_normal V K] at hg
      exact Set.mem_mul.mp hg),
    avg_product hG N K V (V ⊔ K) le_sup_right le_sup_left (fun g hg => by
      rw [sup_comm, ← SetLike.mem_coe, Subgroup.normal_mul K V] at hg
      exact Set.mem_mul.mp hg)]

omit [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G] in
/-- A function in the coinduced space takes the same value at `ι l` and at `1`
when `l` acts trivially. -/
theorem ev_of_trivial {ι : L →* G} (M : S k L) (l : L) (hl : ∀ m : M, M.representation l m = m)
    (f : (functions ι).obj M) : ev ι M (ι l) f = ev ι M 1 f := by
  have h := f.val.property l 1
  rw [mul_one] at h
  exact h.trans (hl _)

/-- The standard intertwiner does not see averaging over a normal subgroup `K`
whose elements are products `u ι(l) v` with `l` acting trivially. -/
theorem standard_avg {ι : L →* G} (D : Pair ι) (hG : InvertibleProOrder k G)
    (M : S k L) (K : Subgroup G) [K.Normal]
    (hK : ∀ k ∈ K, ∃ u ∈ D.U, ∃ l : L, (∀ m : M, M.representation l m = m) ∧
      ∃ v ∈ D.V, u * ι l * v = k)
    (y : (functions ι).obj M) :
    hom ((standard D hG).app M) (avg hG ((functions ι).obj M) K y) = hom ((standard D hG).app M) y := by
  apply ev_ext
  intro g
  rw [standard_apply D hG, standard_apply D hG, ← avg_normalizer hG _ K (mem_normalizer_of_normal K g) y,
    avg_comm_of_normal hG _ D.V K]
  refine map_avg_const hG _ K ((ev ι M 1).comp (avg hG ((functions ι).obj M) D.U))
    (avg hG ((functions ι).obj M) D.V (((functions ι).obj M).representation g y))
    (ev ι M 1 (avg hG ((functions ι).obj M) D.U (avg hG ((functions ι).obj M) D.V
      (((functions ι).obj M).representation g y)))) fun k hk => ?_
  obtain ⟨u, hu, l, hl, v, hv, rfl⟩ := hK k hk
  change ev ι M 1 (avg hG ((functions ι).obj M) D.U (((functions ι).obj M).representation
    (u * ι l * v) (avg hG ((functions ι).obj M) D.V (((functions ι).obj M).representation g y)))) = _
  rw [map_mul, map_mul, Module.End.mul_apply, Module.End.mul_apply, avg_fixed hG _ D.V hv,
    avg_apply hG _ D.U hu, avg_normalizer hG _ D.U (D.normU l), ev_action, one_mul,
    ev_of_trivial M l hl]

variable {ι : L →* G} {ι' : L' →* H}

variable {D : Pair ι} {D' : Pair ι'}

theorem op_pull (F : D.Hom D')
    (hG : InvertibleProOrder k G) (hH : InvertibleProOrder k H)
    (N : S k H) (x : N) :
    hom ((op D hG) ((pull F.q F.cont).obj N)) x = hom ((op D' hH) N) x := by
  have h1 := avg_pull hG hH F.q F.cont N D.V x
  have h2 := avg_pull hG hH F.q F.cont N D.U (avg hH N D'.V x)
  rw [F.mapV] at h1
  rw [F.mapU] at h2
  exact (congrArg (avg hG ((pull F.q F.cont).obj N) D.U) h1).trans h2

/-- The component of the inflation isomorphism for restriction. -/
def resInflHom (F : D.Hom D')
    (hG : InvertibleProOrder k G) (hH : InvertibleProOrder k H)
    (N : S k H) :
    (pull (k := k) F.q F.cont ⋙ (res D hG)).obj N ⟶ ((res D' hH) ⋙ pull (k := k) F.qL F.contL).obj N := ofHom
  { toLinearMap := LinearMap.codRestrict (hom ((ordered D' hH).app N)).range.toSubmodule
      (hom ((ordered D hG).app ((pull (k := k) F.q F.cont).obj N))).range.toSubmodule.subtype (by
        rintro ⟨_, y, rfl⟩
        exact ⟨y, (op_pull F hG hH N y).symm⟩)
    isIntertwining' := fun l => LinearMap.ext fun x => Subtype.ext (by
      change N.representation (F.q (ι l)) x.val = N.representation (ι' (F.qL l)) x.val
      rw [F.comm]) }

/-- The inverse component. -/
def resInflInv (F : D.Hom D')
    (hG : InvertibleProOrder k G) (hH : InvertibleProOrder k H)
    (N : S k H) :
    ((res D' hH) ⋙ pull (k := k) F.qL F.contL).obj N ⟶ (pull (k := k) F.q F.cont ⋙ (res D hG)).obj N := ofHom
  { toLinearMap := LinearMap.codRestrict
      (hom ((ordered D hG).app ((pull (k := k) F.q F.cont).obj N))).range.toSubmodule
      (hom ((ordered D' hH).app N)).range.toSubmodule.subtype (by
        rintro ⟨_, y, rfl⟩
        exact ⟨y, op_pull F hG hH N y⟩)
    isIntertwining' := fun l => LinearMap.ext fun x => Subtype.ext (by
      change N.representation (ι' (F.qL l)) x.val = N.representation (F.q (ι l)) x.val
      rw [F.comm]) }

/- Equalities between vectors of the two differently described subspaces are proved
through `LinearMap.codRestrict_apply`, so that the kernel never compares the two
range predicates. -/
theorem resInflHom_val (F : D.Hom D')
    (hG : InvertibleProOrder k G) (hH : InvertibleProOrder k H)
    (N : S k H) (x : (pull F.q F.cont ⋙ (res D hG)).obj N) :
    (hom (resInflHom F hG hH N) x).val = x.val :=
  (LinearMap.codRestrict_apply _ _ x).trans (Submodule.subtype_apply x)

theorem resInflInv_val (F : D.Hom D')
    (hG : InvertibleProOrder k G) (hH : InvertibleProOrder k H)
    (N : S k H) (x : ((res D' hH) ⋙ pull F.qL F.contL).obj N) :
    (hom (resInflInv F hG hH N) x).val = x.val :=
  (LinearMap.codRestrict_apply _ _ x).trans (Submodule.subtype_apply x)

/-- Parahoric restriction commutes with inflation (pullback along `q` and `qL`).
The isomorphism is the identity on underlying vectors. -/
def resInfl (F : D.Hom D')
    (hG : InvertibleProOrder k G) (hH : InvertibleProOrder k H) :
    pull (k := k) F.q F.cont ⋙ (res D hG) ≅ (res D' hH) ⋙ pull (k := k) F.qL F.contL :=
  NatIso.ofComponents
    (fun N =>
      { hom := resInflHom F hG hH N
        inv := resInflInv F hG hH N
        hom_inv_id := hom_ext fun x =>
          Subtype.ext ((resInflInv_val F hG hH N _).trans (resInflHom_val F hG hH N x))
        inv_hom_id := hom_ext fun x =>
          Subtype.ext ((resInflHom_val F hG hH N _).trans (resInflInv_val F hG hH N x)) })
    (fun {N N'} f => hom_ext fun x => by
      apply Subtype.ext
      change (hom (resInflHom F hG hH N') (hom ((pull (k := k) F.q F.cont ⋙ (res D hG)).map f) x)).val =
        (hom (((res D' hH) ⋙ pull (k := k) F.qL F.contL).map f) (hom (resInflHom F hG hH N) x)).val
      exact (resInflHom_val F hG hH N' _).trans (congrArg (hom f) (resInflHom_val F hG hH N x)).symm)

/-- Composition with `q`, from coinduced functions on `H` to coinduced functions on `G`. -/
def inflFun (F : D.Hom D') (M : S k L') :
    (pull F.q F.cont).obj ((functions ι').obj M) ⟶
      (functions ι).obj ((pull F.qL F.contL).obj M) :=
  ofHom (smoothLift ((pull F.q F.cont).obj ((functions ι').obj M)).isSmooth
    { toFun := fun f => ⟨fun g => f.val.val (F.q g), by
        intro l g
        change f.val.val (F.q (ι l * g)) = M.representation (F.qL l) (f.val.val (F.q g))
        rw [map_mul, F.comm]
        exact f.val.property (F.qL l) (F.q g)⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      isIntertwining' := fun g => LinearMap.ext fun f => Subtype.ext (funext fun x => by
        change f.val.val (F.q x * F.q g) = f.val.val (F.q (x * g))
        rw [map_mul]) })

omit [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]
  [CompactSpace H] [T2Space H] [TotallyDisconnectedSpace H] in
theorem ev_inflFun (F : D.Hom D') (M : S k L') (f : (functions ι').obj M) (g : G) :
    ev ι ((pull F.qL F.contL).obj M) g (hom (inflFun F M) f) = ev ι' M (F.q g) f := rfl

omit [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]
  [CompactSpace H] [T2Space H] [TotallyDisconnectedSpace H] in
theorem inflFun_injective (F : D.Hom D') (hq : Function.Surjective F.q) (M : S k L') :
    Function.Injective (hom (inflFun F M)) := by
  intro f f' h
  apply ev_ext
  intro x
  obtain ⟨g, rfl⟩ := hq x
  rw [← ev_inflFun F, ← ev_inflFun F, h]

/-- Composition with `q` intertwines the two standard intertwiners. -/
theorem standard_inflFun (F : D.Hom D')
    (hG : InvertibleProOrder k G) (hH : InvertibleProOrder k H)
    (M : S k L') (f : (functions ι').obj M) :
    hom ((standard D hG).app ((pull F.qL F.contL).obj M)) (hom (inflFun F M) f) =
      hom (inflFun F M) (hom ((standard D' hH).app M) f) := by
  apply ev_ext
  intro g
  rw [standard_apply D hG, ← (hom (inflFun F M)).isIntertwining, ← avg_natural hG D.V,
    ← avg_natural hG D.U, ev_inflFun F, ev_inflFun F, standard_apply D' hH, map_one]
  exact congrArg (ev ι' M 1) (op_pull F hG hH _ _)

omit [T2Space G] [TotallyDisconnectedSpace G] [TotallyDisconnectedSpace H] in
/-- A coinduced function on `G` that is invariant under the kernel of `q` comes from
a coinduced function on the quotient `H`. -/
theorem exists_inflFun (F : D.Hom D') (hq : Function.Surjective F.q)
    (hqL : Function.Surjective F.qL) (M : S k L')
    (y : (functions ι).obj ((pull F.qL F.contL).obj M))
    (hy : ∀ k, F.q k = 1 →
      ((functions ι).obj ((pull F.qL F.contL).obj M)).representation k y = y) :
    ∃ f, hom (inflFun F M) f = y := by
  have key : ∀ a b, F.q a = F.q b → y.val.val a = y.val.val b := by
    intro a b hab
    have h1 : F.q (a⁻¹ * b) = 1 := by rw [map_mul, map_inv, hab, inv_mul_cancel]
    have h2 := congrArg (ev ι _ a) (hy _ h1)
    rw [ev_action, mul_inv_cancel_left] at h2
    exact h2.symm
  let s := Function.surjInv hq
  have hs : ∀ h, F.q (s h) = h := Function.surjInv_eq hq
  refine ⟨⟨⟨fun h => y.val.val (s h), ?_⟩, ?_⟩, ?_⟩
  · intro l' h
    obtain ⟨l, rfl⟩ := hqL l'
    change y.val.val (s (ι' (F.qL l) * h)) = M.representation (F.qL l) (y.val.val (s h))
    rw [key (s (ι' (F.qL l) * h)) (ι l * s h) (by rw [hs, map_mul, F.comm, hs])]
    exact y.val.property l (s h)
  · obtain ⟨U, hU⟩ := y.property
    refine ⟨⟨U.toSubgroup.map F.q, F.q.isOpenMap_of_sigmaCompact hq F.cont _ U.isOpen⟩, fun k => ?_⟩
    obtain ⟨g, hg, e⟩ := k.property
    apply Subtype.ext
    funext h
    change y.val.val (s (h * k.val)) = y.val.val (s h)
    rw [key (s (h * k.val)) (s h * g) (by rw [hs, map_mul, hs, e])]
    exact congrFun (congrArg Subtype.val (hU ⟨g,hg⟩)) (s h)
  · apply ev_ext
    intro g
    change y.val.val (s (F.q g)) = y.val.val g
    exact key _ _ (hs _)

omit [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]
  [CompactSpace H] [T2Space H] [TotallyDisconnectedSpace H] in
theorem inflFun_natural (F : D.Hom D') {M M' : S k L'} (f : M ⟶ M')
    (y : (functions ι').obj M) :
    hom (inflFun F M') (hom ((functions ι').map f) y) =
      hom ((functions ι).map ((pull F.qL F.contL).map f)) (hom (inflFun F M) y) :=
  ev_ext fun _ => rfl

/-- The component of the inflation isomorphism for induction, before inversion. -/
def indInflHom (F : D.Hom D')
    (hG : InvertibleProOrder k G) (hH : InvertibleProOrder k H)
    (M : S k L') :
    ((ind D' hH) ⋙ pull (k := k) F.q F.cont).obj M ⟶ (pull (k := k) F.qL F.contL ⋙ (ind D hG)).obj M := ofHom
  { toLinearMap := LinearMap.codRestrict
      (hom ((standard D hG).app ((pull (k := k) F.qL F.contL).obj M))).range.toSubmodule
      ((hom (inflFun F M)).toLinearMap.comp
        (hom ((standard D' hH).app M)).range.toSubmodule.subtype) (by
        rintro ⟨_, y, rfl⟩
        exact ⟨hom (inflFun F M) y, standard_inflFun F hG hH M y⟩)
    isIntertwining' := fun g => LinearMap.ext fun x => Subtype.ext
      ((hom (inflFun F M)).isIntertwining _ _ g x.val) }

theorem indInflHom_val (F : D.Hom D')
    (hG : InvertibleProOrder k G) (hH : InvertibleProOrder k H)
    (M : S k L') (x : ((ind D' hH) ⋙ pull F.q F.cont).obj M) :
    (hom (indInflHom F hG hH M) x).val = hom (inflFun F M) x.val :=
  LinearMap.codRestrict_apply _ _ x

section Deflation
variable (F : D.Hom D') (hG : InvertibleProOrder k G) (hq : Function.Surjective F.q)
  (hD : D.IsProduct) (hD' : D'.IsProduct)

omit [TotallyDisconnectedSpace H] in
include hq hD hD' in
private theorem exists_deflFun (M : S k L') (y : (functions ι).obj ((pull F.qL F.contL).obj M)) :
    ∃ f, hom (inflFun F M) f = avg hG ((functions ι).obj ((pull F.qL F.contL).obj M)) F.q.ker y :=
  exists_inflFun F hq (F.surjective_qL hD hD' hq) M _ fun _ hg =>
    avg_fixed hG _ F.q.ker (MonoidHom.mem_ker.mpr hg) y

/-- Average a smooth coinduced function over the kernel and descend it. -/
def deflFun (M : S k L') : (functions ι).obj ((pull F.qL F.contL).obj M) ⟶
    (pull F.q F.cont).obj ((functions ι').obj M) := by
  let N := (functions ι).obj ((pull F.qL F.contL).obj M)
  let d := fun y : N => (exists_deflFun F hG hq hD hD' M y).choose
  have hd (y : N) : hom (inflFun F M) (d y) = avg hG N F.q.ker y :=
    (exists_deflFun F hG hq hD hD' M y).choose_spec
  refine ofHom { toFun := d, map_add' := ?_, map_smul' := ?_, isIntertwining' := ?_ }
  · intro x y
    apply inflFun_injective F hq M
    rw [map_add, hd, hd, hd, map_add]
  · intro c x
    apply inflFun_injective F hq M
    change hom (inflFun F M) (d (c • x)) = hom (inflFun F M) (c • d x)
    rw [map_smul, hd, hd, map_smul]
  · intro g
    apply LinearMap.ext
    intro x
    apply inflFun_injective F hq M
    change hom (inflFun F M) (d (N.representation g x)) = hom (inflFun F M)
      (((pull F.q F.cont).obj ((functions ι').obj M)).representation g (d x))
    rw [(hom (inflFun F M)).isIntertwining, hd, hd, avg_normalizer hG N _
      (mem_normalizer_of_normal F.q.ker g)]

omit [TotallyDisconnectedSpace H] in
theorem inflFun_deflFun (M : S k L') (y : (functions ι).obj ((pull F.qL F.contL).obj M)) :
    hom (inflFun F M) (hom (deflFun F hG hq hD hD' M) y) =
      avg hG ((functions ι).obj ((pull F.qL F.contL).obj M)) F.q.ker y :=
  (exists_deflFun F hG hq hD hD' M y).choose_spec

omit [TotallyDisconnectedSpace H] in
theorem deflFun_evaluation (M : S k L') (y : (functions ι).obj ((pull F.qL F.contL).obj M)) (g : G) :
    ev ι' M (F.q g) (hom (deflFun F hG hq hD hD' M) y) =
      ev ι ((pull F.qL F.contL).obj M) g
        (avg hG ((functions ι).obj ((pull F.qL F.contL).obj M)) F.q.ker y) :=
  congrArg (ev ι ((pull F.qL F.contL).obj M) g) (inflFun_deflFun F hG hq hD hD' M y)

omit [TotallyDisconnectedSpace H] in
theorem deflFun_natural {M M' : S k L'} (f : M ⟶ M')
    (y : (functions ι).obj ((pull F.qL F.contL).obj M)) :
    hom (deflFun F hG hq hD hD' M') (hom ((functions ι).map ((pull F.qL F.contL).map f)) y) =
      hom ((functions ι').map f) (hom (deflFun F hG hq hD hD' M) y) := by
  apply inflFun_injective F hq M'
  rw [inflFun_deflFun, inflFun_natural, inflFun_deflFun, avg_natural]

omit [IsTopologicalGroup H] [CompactSpace H] [T2Space H] [TotallyDisconnectedSpace H] in
include hD hD' in
theorem standard_kernel_avg (M : S k L') (y : (functions ι).obj ((pull F.qL F.contL).obj M)) :
    hom ((standard D hG).app ((pull F.qL F.contL).obj M))
        (avg hG ((functions ι).obj ((pull F.qL F.contL).obj M)) F.q.ker y) =
      hom ((standard D hG).app ((pull F.qL F.contL).obj M)) y := by
  refine standard_avg D hG _ F.q.ker (fun k hk => ?_) y
  obtain ⟨u, hu, -, l, hl, v, hv, -, e⟩ := F.kernel_factors hD hD' k (MonoidHom.mem_ker.mp hk)
  refine ⟨u, hu, l, fun m => ?_, v, hv, e⟩
  change M.representation (F.qL l) m = m
  rw [hl, map_one]
  rfl

end Deflation

theorem indInflHom_bijective (F : D.Hom D')
    (hG : InvertibleProOrder k G) (hH : InvertibleProOrder k H)
    (hq : Function.Surjective F.q) (hD : D.IsProduct) (hD' : D'.IsProduct)
    (M : S k L') : Function.Bijective (hom (indInflHom F hG hH M)) := by
  constructor
  · intro x x' h
    apply Subtype.ext
    apply inflFun_injective F hq M
    rw [← indInflHom_val F hG hH, ← indInflHom_val F hG hH, h]
  · intro z
    obtain ⟨y, hy⟩ := onto_surjective (standard D hG) ((pull F.qL F.contL).obj M) z
    let f := hom (deflFun F hG hq hD hD' M) y
    refine ⟨hom (onto (standard D' hH) M) f, Subtype.ext ?_⟩
    rw [indInflHom_val F hG hH, ← hy]
    refine (standard_inflFun F hG hH M f).symm.trans ?_
    dsimp only [f]
    rw [inflFun_deflFun, standard_kernel_avg F hG hD hD']
    rfl

/-- Parahoric induction commutes with inflation, for products when `q` is
surjective. The inverse is composition with `q`. -/
def indInfl (F : D.Hom D')
    (hG : InvertibleProOrder k G) (hH : InvertibleProOrder k H)
    (hq : Function.Surjective F.q) (hD : D.IsProduct) (hD' : D'.IsProduct) :
    pull (k := k) F.qL F.contL ⋙ (ind D hG) ≅ (ind D' hH) ⋙ pull (k := k) F.q F.cont :=
  (NatIso.ofComponents
    (fun M => SmoothRep.mkIso ((hom (indInflHom F hG hH M)).ofBijective
      (indInflHom_bijective F hG hH hq hD hD' M)))
    (fun {M M'} f => hom_ext fun x => Subtype.ext <|
      (indInflHom_val F hG hH M' _).trans ((inflFun_natural F f x.val).trans
        (congrArg (hom ((functions ι).map ((pull (k := k) F.qL F.contL).map f)))
          (indInflHom_val F hG hH M x)).symm))).symm

variable (F : D.Hom D') (hG : InvertibleProOrder k G) (hH : InvertibleProOrder k H)

/-- On the ordered image the restriction comparison preserves the vector. -/
theorem resInfl_apply (N : S k H) (x : (res D hG).obj ((pull F.q F.cont).obj N)) :
    (hom ((resInfl F hG hH).hom.app N) x).val = x.val := resInflHom_val F hG hH N x

/-- The square also commutes before passing to the image. -/
theorem resInfl_project (N : S k H) (x : N) :
    hom ((resInfl F hG hH).hom.app N)
        (hom (project D hG ((pull F.q F.cont).obj N)) x) =
      hom (project D' hH N) x :=
  Subtype.ext ((resInfl_apply F hG hH N _).trans (op_pull F hG hH N x))

variable (hq : Function.Surjective F.q) (hD : D.IsProduct) (hD' : D'.IsProduct)

/-- The inverse induction comparison pulls functions back along the quotient. -/
theorem indInfl_inv_apply (M : S k L') (x : (ind D' hH).obj M) (g : G) :
    ev ι ((pull F.qL F.contL).obj M) g
      (hom ((indInfl F hG hH hq hD hD').inv.app M) x).val = ev ι' M (F.q g) x.val :=
  congrArg (ev ι ((pull F.qL F.contL).obj M) g) (indInflHom_val F hG hH M x)

/-- Evaluation of the forward induction comparison on any representative. -/
theorem indInfl_apply (M : S k L') (x : (ind D hG).obj ((pull F.qL F.contL).obj M)) (g : G) :
    ev ι' M (F.q g) (hom ((indInfl F hG hH hq hD hD').hom.app M) x).val =
      ev ι ((pull F.qL F.contL).obj M) g x.val := by
  rw [← indInfl_inv_apply F hG hH hq hD hD']
  apply congrArg (ev ι ((pull F.qL F.contL).obj M) g)
  apply congrArg Subtype.val
  exact congrArg (fun f => hom f x) ((indInfl F hG hH hq hD hD').hom_inv_id_app M)

/-- Applying the standard operator and then descending recovers the ordered
image of the original function downstairs. -/
theorem indInfl_onto (M : S k L') (f : (functions ι').obj M) :
    hom ((indInfl F hG hH hq hD hD').hom.app M)
      (hom (onto (standard D hG) ((pull F.qL F.contL).obj M)) (hom (inflFun F M) f)) =
    hom (onto (standard D' hH) M) f := by
  apply Subtype.ext
  apply ev_ext
  intro g
  obtain ⟨g, rfl⟩ := hq g
  rw [indInfl_apply]
  exact congrArg (ev ι ((pull F.qL F.contL).obj M) g) (standard_inflFun F hG hH M f)

/-- On arbitrary functions the comparison intertwines the two maps onto the
standard images via averaging over the kernel and descent. -/
theorem indInfl_onto_deflFun (M : S k L') (y : (functions ι).obj ((pull F.qL F.contL).obj M)) :
    hom ((indInfl F hG hH hq hD hD').hom.app M)
        (hom (onto (standard D hG) ((pull F.qL F.contL).obj M)) y) =
      hom (onto (standard D' hH) M) (hom (deflFun F hG hq hD hD' M) y) := by
  rw [← indInfl_onto F hG hH hq hD hD', inflFun_deflFun]
  exact congrArg (hom ((indInfl F hG hH hq hD hD').hom.app M))
    (Subtype.ext (standard_kernel_avg F hG hD hD' M y).symm)

end Langlands.Parahoric.Coefficients
