import Langlands.Covering.BrylinskiDeligne.LocalSplitCoverSection
import Langlands.Covering.BrylinskiDeligne.LocalSplitCoverUniqueness

/-! # The big-cell section of the `n`-fold cover

Let `F` be a nonarchimedean local field containing a primitive `n`-th root of unity and let
`Cover hζ S` be the `n`-fold cover of `G(F)` (module
`Langlands.Covering.BrylinskiDeligne.LocalSplitCover`).

* `posOrder q`, `negOrder q`: the positive roots by increasing height and the negative roots by
  decreasing height; every element of `U⁺(k)` (resp. `U⁻(k)`) is an ordered product of root points
  in this order (`exists_eq_prod_posOrder`, `exists_eq_prod_negOrder`).
* `eqOn_rootSubgroupPoints`, `conj_eq_of_mult`: maps to the cover that are multiplicative on
  `U_Ψ(F)` and lie over the inclusion agree there, and are compatible with conjugation.
* `sPlus`, `sMinus`: the splittings over `U⁺(F)` and `U⁻(F)`, extended by `1`.
* `bigCell`, `sigma`: the big cell `Ω = U⁻(F) T(F) U⁺(F)` and the section
  `σ(v t u) = s⁻(v) · t̃ · s⁺(u)` on it, with `t̃ = sectionLift hζ S t` (`sigma_cell`).
* Exact equivariances: `sigma_mul_left` (left `U⁻(F)`), `sigma_mul_right` (right `U⁺(F)`),
  `sigma_torus_mul` (left `n`-th powers of `T(F)`), and the rank-one exchanges
  `sigma_rootLift_mul` (left `x_i(c)`) and `sigma_mul_rootLift` (right `x_{-i}(e)`) for a simple
  root `α_i` when `1 + bc` (resp. `1 + ea`) is the `n`-th power of a unit in `Fˣ`.
-/

noncomputable section

universe u v

open AlgebraicGeometry CategoryTheory Topology Filter
open Langlands.GroupScheme Langlands.GroupScheme.SplitExistence Langlands.GroupTheory
  Langlands.KTheory

namespace Langlands.Covering.BrylinskiDeligne.LocalSplitCover

open SplitK2Cover SplitCoverFullSteinbergRootData SplitReductiveCoverAssembly
open scoped CategoryTheory.MonObj

set_option autoImplicit false

private local instance {k : Type u} [Field k] {G D C : GroupScheme (Spec (CommRingCat.of k))}
    [IsAffineHom G.X.hom] [IsAffineHom C.X.hom] {p : SplitPinning G} {d : D ⟶ G} {π : C ⟶ D}
    {h : IsSimplyConnectedDerivedCover d π} (q : p.DerivedCoverPinning d π h) :
    q.pinning.rootDatum.IsReduced :=
  q.pinning.isReduced

/-! ### Positive and negative roots in order of height -/

section Orders

variable {k : Type u} [Field k] {G D C : GroupScheme (Spec (CommRingCat.of k))}
  [IsAffineHom G.X.hom] [IsAffineHom C.X.hom] {p : SplitPinning G} {d : D ⟶ G} {π : C ⟶ D}
  {h : IsSimplyConnectedDerivedCover d π} (q : p.DerivedCoverPinning d π h)

/-- The positive roots of the cover. -/
abbrev posRoots : Set q.pinning.rootIndex := {a | q.pinning.base.IsPos a}

/-- The negative roots of the cover. -/
abbrev negRoots : Set q.pinning.rootIndex := {a | ¬ q.pinning.base.IsPos a}

theorem isClosedPositive_posRoots :
    IsClosedPositive q.pinning.rootDatum (rootHeight q) (posRoots q) := by
  have e : posRoots q = {j | 0 < rootHeight q (q.pinning.rootDatum.root j)} :=
    Set.ext fun a => isPos_iff_rootHeight q a
  rw [e]
  exact isClosedPositive_setOf_pos _ _

theorem isClosedPositive_negRoots :
    IsClosedPositive q.pinning.rootDatum (-rootHeight q) (negRoots q) := by
  have e : negRoots q = {j | 0 < (-rootHeight q) (q.pinning.rootDatum.root j)} :=
    Set.ext fun a => by
      simp only [Set.mem_ofPred_eq, AddMonoidHom.neg_apply, Left.neg_pos_iff]
      exact not_isPos_iff_rootHeight q a
  rw [e]
  exact isClosedPositive_setOf_pos _ _

/-- The positive roots, in order of increasing height. -/
def posList : List q.pinning.rootIndex :=
  letI : Fintype q.pinning.rootIndex := Fintype.ofFinite _
  ChevalleyData.heightList q.pinning.rootDatum (rootHeight q) (posRoots q)

/-- The negative roots, in order of decreasing height. -/
def negList : List q.pinning.rootIndex :=
  letI : Fintype q.pinning.rootIndex := Fintype.ofFinite _
  ChevalleyData.heightList q.pinning.rootDatum (-rootHeight q) (negRoots q)

theorem mem_posList {a : q.pinning.rootIndex} : a ∈ posList q ↔ a ∈ posRoots q := by
  let : Fintype q.pinning.rootIndex := Fintype.ofFinite _
  exact ChevalleyData.mem_heightList

theorem mem_negList {a : q.pinning.rootIndex} : a ∈ negList q ↔ a ∈ negRoots q := by
  let : Fintype q.pinning.rootIndex := Fintype.ofFinite _
  exact ChevalleyData.mem_heightList

theorem posList_nodup : (posList q).Nodup := by
  let : Fintype q.pinning.rootIndex := Fintype.ofFinite _
  exact ChevalleyData.heightList_nodup

theorem negList_nodup : (negList q).Nodup := by
  let : Fintype q.pinning.rootIndex := Fintype.ofFinite _
  exact ChevalleyData.heightList_nodup

theorem posList_sorted : (posList q).Pairwise fun a c =>
    rootHeight q (q.pinning.rootDatum.root a) ≤ rootHeight q (q.pinning.rootDatum.root c) := by
  let : Fintype q.pinning.rootIndex := Fintype.ofFinite _
  exact ChevalleyData.heightList_sorted

theorem negList_sorted : (negList q).Pairwise fun a c =>
    (-rootHeight q) (q.pinning.rootDatum.root a) ≤ (-rootHeight q) (q.pinning.rootDatum.root c) := by
  let : Fintype q.pinning.rootIndex := Fintype.ofFinite _
  exact ChevalleyData.heightList_sorted

open Classical in
/-- The enumeration of the positive roots by increasing height. -/
def posOrder : Fin (posList q).length ≃ {a // q.pinning.base.IsPos a} :=
  (List.Nodup.getEquiv _ (posList_nodup q)).trans
    (Equiv.subtypeEquivRight fun _ => mem_posList q)

open Classical in
/-- The enumeration of the negative roots by decreasing height. -/
def negOrder : Fin (negList q).length ≃ {a // ¬ q.pinning.base.IsPos a} :=
  (List.Nodup.getEquiv _ (negList_nodup q)).trans
    (Equiv.subtypeEquivRight fun _ => mem_negList q)

theorem posOrder_apply (r : Fin (posList q).length) :
    (posOrder q r : q.pinning.rootIndex) = (posList q)[r] :=
  rfl

theorem negOrder_apply (r : Fin (negList q).length) :
    (negOrder q r : q.pinning.rootIndex) = (negList q)[r] :=
  rfl

variable {CD : ChevalleyLieData q.pinning.rootDatum q.pinning.base}
  (M : CD.toChevalleyData.ChevGroup k)

/-- `St → G(k)` is injective on the subgroup generated by the positive root generators. -/
theorem injOn_posRoots : Set.InjOn (steinbergPoints q M)
    (steinbergRootSubgroup k (chevalleySteinbergData CD .atLeastTwo) (posRoots q)) :=
  rootSubgroupInjective q M (rootHeight q) (posRoots q) (isClosedPositive_posRoots q)

/-- `St → G(k)` is injective on the subgroup generated by the negative root generators. -/
theorem injOn_negRoots : Set.InjOn (steinbergPoints q M)
    (steinbergRootSubgroup k (chevalleySteinbergData CD .atLeastTwo) (negRoots q)) :=
  rootSubgroupInjective q M (-rootHeight q) (negRoots q) (isClosedPositive_negRoots q)

/-- An ordered product of root points of `Ψ` lies in `U_Ψ(k)`. -/
theorem prod_ofFn_rootPoint_mem {Ψ : Set q.pinning.rootIndex} {m : ℕ}
    (f : Fin m → q.pinning.rootIndex) (hf : ∀ r, f r ∈ Ψ) (a : Fin m → k) :
    (List.ofFn fun r => rootPoint q M (f r) (a r)).prod ∈ rootSubgroupPoints q M Ψ := by
  refine list_prod_mem fun g hg => ?_
  obtain ⟨r, rfl⟩ := List.mem_ofFn.mp hg
  exact rootPoint_mem q M (hf r) _

/-- **Ordered products in `U⁺(k)`.** Every element of `U⁺(k)` is an ordered product of root
points over the positive roots in order of increasing height. -/
theorem exists_eq_prod_posOrder {g : rationalPoints G}
    (hg : g ∈ rootSubgroupPoints q M (posRoots q)) :
    ∃ b : Fin (posList q).length → k,
      g = (List.ofFn fun r => rootPoint q M (posOrder q r) (b r)).prod := by
  obtain ⟨z, hz, rfl⟩ := hg
  have e : {j | j ∈ posList q} = posRoots q := Set.ext fun _ => mem_posList q
  have hS : IsClosedPositive q.pinning.rootDatum (rootHeight q) {j | j ∈ posList q} := by
    rw [e]
    exact isClosedPositive_posRoots q
  have hz' : z ∈ SteinbergRootGroup.rootsSub (fullSteinbergRootGroup CD M)
      {j | j ∈ posList q} := by
    rw [e]
    exact hz
  obtain ⟨c, hc⟩ := SteinbergRootGroup.exists_ordered_product (fullSteinbergRootGroup CD M)
    (posList q) (posList_nodup q) (posList_sorted q) hS hz'
  change z = ((posList q).map fun j =>
    FullSteinbergGroup.rootGenerator (chevalleySteinbergData CD .atLeastTwo) j (c j)).prod at hc
  refine ⟨fun r => c (posList q)[r], ?_⟩
  rw [hc, map_list_prod, List.map_map, ← List.ofFn_getElem_eq_map]
  rfl

/-- **Ordered products in `U⁻(k)`.** -/
theorem exists_eq_prod_negOrder {g : rationalPoints G}
    (hg : g ∈ rootSubgroupPoints q M (negRoots q)) :
    ∃ a : Fin (negList q).length → k,
      g = (List.ofFn fun r => rootPoint q M (negOrder q r) (a r)).prod := by
  obtain ⟨z, hz, rfl⟩ := hg
  have e : {j | j ∈ negList q} = negRoots q := Set.ext fun _ => mem_negList q
  have hS : IsClosedPositive q.pinning.rootDatum (-rootHeight q) {j | j ∈ negList q} := by
    rw [e]
    exact isClosedPositive_negRoots q
  have hz' : z ∈ SteinbergRootGroup.rootsSub (fullSteinbergRootGroup CD M)
      {j | j ∈ negList q} := by
    rw [e]
    exact hz
  obtain ⟨c, hc⟩ := SteinbergRootGroup.exists_ordered_product (fullSteinbergRootGroup CD M)
    (negList q) (negList_nodup q) (negList_sorted q) hS hz'
  change z = ((negList q).map fun j =>
    FullSteinbergGroup.rootGenerator (chevalleySteinbergData CD .atLeastTwo) j (c j)).prod at hc
  refine ⟨fun r => c (negList q)[r], ?_⟩
  rw [hc, map_list_prod, List.map_map, ← List.ofFn_getElem_eq_map]
  rfl

end Orders

/-! ### Splittings over unipotent subgroups -/

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {n : ℕ} [NeZero n] (hζ : (primitiveRoots n F).Nonempty)
  {G D C : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom] [IsAffineHom C.X.hom]
  {p : SplitPinning G} {d : D ⟶ G} {π : C ⟶ D} {h : IsSimplyConnectedDerivedCover d π}
  {q : p.DerivedCoverPinning d π h} {CD : ChevalleyLieData q.pinning.rootDatum q.pinning.base}
  {M : CD.toChevalleyData.ChevGroup F} {Q : WeylInvariantQuadraticForm p}
  {δ : BisectorDatum p Q} {E : Type v} [Group E] (S : SteinbergTorusCover q M δ E)

/-- The root lifts invert under negation of the parameter. -/
theorem rootLift_neg (α : q.pinning.rootIndex) (s : F) :
    rootLift hζ S α (-s) = (rootLift hζ S α s)⁻¹ := by
  refine eq_inv_of_mul_eq_one_left ?_
  rw [← rootLift_add, neg_add_cancel, rootLift_zero]

include hζ S in
/-- **Torus conjugation in `G(F)`.** Conjugation by a point of `T(F)` scales the parameter of a
root point. -/
theorem torusMap_conj_rootPoint (t : rationalPoints p.torus.toGrp) (α : q.pinning.rootIndex)
    (s : F) : ∃ c : F, torusMap (p.derivedCoverChoice d π h) t * rootPoint q M α s *
      (torusMap (p.derivedCoverChoice d π h) t)⁻¹ = rootPoint q M α c := by
  have e := congrArg (extension hζ S).rightHom (torusLift_conj_rootLift hζ S
    (LocalTorusCover.sectionMap hζ p.isSplitTorus δ.bisector t) α s)
  rw [map_mul, map_mul, map_inv, rightHom_torusLift, rightHom_rootLift, rightHom_rootLift,
    LocalTorusCover.rightHom_sectionMap] at e
  exact ⟨_, e⟩

include hζ S in
/-- `T(F)` normalizes `U_Ψ(F)`. -/
theorem torusMap_conj_mem (Ψ : Set q.pinning.rootIndex) (t : rationalPoints p.torus.toGrp)
    {g : rationalPoints G} (hg : g ∈ rootSubgroupPoints q M Ψ) :
    torusMap (p.derivedCoverChoice d π h) t * g * (torusMap (p.derivedCoverChoice d π h) t)⁻¹ ∈
      rootSubgroupPoints q M Ψ := by
  refine conj_mem_rootSubgroupPoints M (fun α hα s => ?_) hg
  obtain ⟨c, hc⟩ := torusMap_conj_rootPoint hζ S t α s
  rw [hc]
  exact rootPoint_mem q M hα c

include hζ S in
/-- `T(F)` normalizes `U_Ψ(F)`: conjugation by the inverse. -/
theorem torusMap_inv_conj_mem (Ψ : Set q.pinning.rootIndex) (t : rationalPoints p.torus.toGrp)
    {g : rationalPoints G} (hg : g ∈ rootSubgroupPoints q M Ψ) :
    (torusMap (p.derivedCoverChoice d π h) t)⁻¹ * g *
        ((torusMap (p.derivedCoverChoice d π h) t)⁻¹)⁻¹ ∈ rootSubgroupPoints q M Ψ := by
  have h0 := torusMap_conj_mem hζ S Ψ (t⁻¹ : rationalPoints p.torus.toGrp) hg
  rwa [show torusMap (p.derivedCoverChoice d π h) (t⁻¹ : rationalPoints p.torus.toGrp) =
    (torusMap (p.derivedCoverChoice d π h) t)⁻¹ from map_inv _ t] at h0

include hζ S in
/-- **The rank-one exchange in `G(F)`.** -/
theorem rootPoint_mul_opposite (i : q.pinning.base.support) {b c : F} (z : Fˣ)
    (hz : 1 + b * c = ((z ^ n : Fˣ) : F)) :
    rootPoint q M i c * rootPoint q M (negIndex q.pinning.rootDatum i) b =
      rootPoint q M (negIndex q.pinning.rootDatum i) (b / (1 + b * c)) *
        torusMap (p.derivedCoverChoice d π h) (TorusSymbol.cocharacterPoint
          (p.rootDatum.coroot (q.simpleEquiv i : p.rootIndex)) (z ^ n)) *
        rootPoint q M i (c / (1 + b * c)) := by
  have e := congrArg (extension hζ S).rightHom (rootLift_mul_opposite hζ S i z hz)
  simpa only [map_mul, rightHom_rootLift, rightHom_sectionLift] using e

section Split

variable {Ψ : Set q.pinning.rootIndex}
  (hinj : Set.InjOn (steinbergPoints q M)
    (steinbergRootSubgroup F (chevalleySteinbergData CD .atLeastTwo) Ψ))

open Classical in
/-- The splitting over `U_Ψ(F)`, extended by `1` outside `U_Ψ(F)`. -/
def splitFun (g : rationalPoints G) : Cover hζ S :=
  if hg : g ∈ rootSubgroupPoints q M Ψ then unipotentSplitting hζ S hinj ⟨g, hg⟩ else 1

theorem splitFun_of_mem {g : rationalPoints G} (hg : g ∈ rootSubgroupPoints q M Ψ) :
    splitFun hζ S hinj g = unipotentSplitting hζ S hinj ⟨g, hg⟩ :=
  dite_eq_left hg

theorem splitFun_mul {g g' : rationalPoints G} (hg : g ∈ rootSubgroupPoints q M Ψ)
    (hg' : g' ∈ rootSubgroupPoints q M Ψ) :
    splitFun hζ S hinj (g * g') = splitFun hζ S hinj g * splitFun hζ S hinj g' := by
  rw [splitFun_of_mem hζ S hinj (mul_mem hg hg'), splitFun_of_mem hζ S hinj hg,
    splitFun_of_mem hζ S hinj hg', ← map_mul]
  rfl

theorem splitFun_one : splitFun hζ S hinj 1 = 1 := by
  rw [splitFun_of_mem hζ S hinj (one_mem _)]
  exact map_one _

theorem rightHom_splitFun {g : rationalPoints G} (hg : g ∈ rootSubgroupPoints q M Ψ) :
    (extension hζ S).rightHom (splitFun hζ S hinj g) = g := by
  rw [splitFun_of_mem hζ S hinj hg]
  exact SplitK2CoverPushout.rightHom_unipotentSplitting S _ hinj ⟨g, hg⟩

theorem splitFun_rootPoint {α : q.pinning.rootIndex} (hα : α ∈ Ψ) (t : F) :
    splitFun hζ S hinj (rootPoint q M α t) = rootLift hζ S α t := by
  rw [splitFun_of_mem hζ S hinj (rootPoint_mem q M hα t)]
  exact SplitK2CoverPushout.unipotentSplitting_rootPoint S _ hinj hα t

theorem splitFun_prod_ofFn {m : ℕ} (f : Fin m → q.pinning.rootIndex) (hf : ∀ r, f r ∈ Ψ)
    (a : Fin m → F) :
    splitFun hζ S hinj (List.ofFn fun r => rootPoint q M (f r) (a r)).prod =
      (List.ofFn fun r => rootLift hζ S (f r) (a r)).prod := by
  induction m with
  | zero => simpa using splitFun_one hζ S hinj
  | succ m ih =>
    rw [List.ofFn_succ, List.prod_cons, List.ofFn_succ, List.prod_cons,
      splitFun_mul hζ S hinj (rootPoint_mem q M (hf 0) _)
        (prod_ofFn_rootPoint_mem q M (fun r => f r.succ) (fun r => hf r.succ) _),
      splitFun_rootPoint hζ S hinj (hf 0),
      ih (fun r => f r.succ) (fun r => hf r.succ) (fun r => a r.succ)]

end Split

/-- **Uniqueness on `U_Ψ(F)`.** Two maps `G(F) → Cover hζ S` that are multiplicative on `U_Ψ(F)`
and have the same projection to `G(F)` there agree on `U_Ψ(F)`: they agree on each root
subgroup by the uniqueness of additive lifts (`eq_of_additive`). -/
theorem eqOn_rootSubgroupPoints {Ψ : Set q.pinning.rootIndex} {f g : rationalPoints G → Cover hζ S}
    (hf : ∀ x ∈ rootSubgroupPoints q M Ψ, ∀ y ∈ rootSubgroupPoints q M Ψ, f (x * y) = f x * f y)
    (hg : ∀ x ∈ rootSubgroupPoints q M Ψ, ∀ y ∈ rootSubgroupPoints q M Ψ, g (x * y) = g x * g y)
    (hfg : ∀ x ∈ rootSubgroupPoints q M Ψ,
      (extension hζ S).rightHom (f x) = (extension hζ S).rightHom (g x)) :
    ∀ x ∈ rootSubgroupPoints q M Ψ, f x = g x := by
  have h1 : ∀ φ : rationalPoints G → Cover hζ S,
      (∀ x ∈ rootSubgroupPoints q M Ψ, ∀ y ∈ rootSubgroupPoints q M Ψ, φ (x * y) = φ x * φ y) →
        φ 1 = 1 := fun φ hφ => by
    have e := hφ 1 (one_mem _) 1 (one_mem _)
    rw [mul_one] at e
    exact mul_eq_left.mp e.symm
  have hinv : ∀ φ : rationalPoints G → Cover hζ S,
      (∀ x ∈ rootSubgroupPoints q M Ψ, ∀ y ∈ rootSubgroupPoints q M Ψ, φ (x * y) = φ x * φ y) →
        ∀ x ∈ rootSubgroupPoints q M Ψ, φ x⁻¹ = (φ x)⁻¹ := fun φ hφ x hx => by
    refine eq_inv_of_mul_eq_one_right ?_
    rw [← hφ x hx x⁻¹ (inv_mem hx), mul_inv_cancel, h1 φ hφ]
  let H : Subgroup (rationalPoints G) :=
    { carrier := {x | x ∈ rootSubgroupPoints q M Ψ ∧ f x = g x}
      mul_mem' := fun {x y} hx hy => ⟨mul_mem hx.1 hy.1, by
        rw [hf _ hx.1 _ hy.1, hg _ hx.1 _ hy.1, hx.2, hy.2]⟩
      one_mem' := ⟨one_mem _, by rw [h1 f hf, h1 g hg]⟩
      inv_mem' := fun {x} hx => ⟨inv_mem hx.1, by
        rw [hinv f hf _ hx.1, hinv g hg _ hx.1, hx.2]⟩ }
  have hle : rootSubgroupPoints q M Ψ ≤ H := by
    refine (rootSubgroupPoints_eq_closure q M Ψ).le.trans ((Subgroup.closure_le _).mpr ?_)
    rintro _ ⟨α, hα, t, rfl⟩
    refine ⟨rootPoint_mem q M hα t, ?_⟩
    have e := eq_of_additive hζ S (f := fun t => f (rootPoint q M α t))
      (g := fun t => g (rootPoint q M α t))
      (fun s t => by
        simp only [rootPoint_add]
        exact hf _ (rootPoint_mem q M hα s) _ (rootPoint_mem q M hα t))
      (fun s t => by
        simp only [rootPoint_add]
        exact hg _ (rootPoint_mem q M hα s) _ (rootPoint_mem q M hα t))
      (fun s => hfg _ (rootPoint_mem q M hα s))
    exact congrFun e t
  exact fun x hx => (hle hx).2

/-- **Conjugation of splittings.** A map that is multiplicative on `U_Ψ(F)` and lies over the
inclusion of `U_Ψ(F)` is compatible with conjugation by any `Y` in the cover whose image
normalizes `U_Ψ(F)`. -/
theorem conj_eq_of_mult {Ψ : Set q.pinning.rootIndex} {φ : rationalPoints G → Cover hζ S}
    (hφ : ∀ x ∈ rootSubgroupPoints q M Ψ, ∀ y ∈ rootSubgroupPoints q M Ψ, φ (x * y) = φ x * φ y)
    (hπ : ∀ x ∈ rootSubgroupPoints q M Ψ, (extension hζ S).rightHom (φ x) = x)
    (Y : Cover hζ S) {y : rationalPoints G} (hYy : (extension hζ S).rightHom Y = y)
    (hY : ∀ x ∈ rootSubgroupPoints q M Ψ, y * x * y⁻¹ ∈ rootSubgroupPoints q M Ψ)
    {x : rationalPoints G} (hx : x ∈ rootSubgroupPoints q M Ψ) :
    φ (y * x * y⁻¹) = Y * φ x * Y⁻¹ := by
  refine eqOn_rootSubgroupPoints hζ S (f := fun x => φ (y * x * y⁻¹))
    (g := fun x => Y * φ x * Y⁻¹) ?_ ?_ ?_ x hx
  · intro a ha b hb
    rw [show y * (a * b) * y⁻¹ = (y * a * y⁻¹) * (y * b * y⁻¹) by group,
      hφ _ (hY a ha) _ (hY b hb)]
  · intro a ha b hb
    rw [hφ a ha b hb]
    group
  · intro a ha
    simp only [map_mul, map_inv, hπ _ (hY a ha), hπ a ha, hYy]

/-! ### The big-cell section -/

/-- The splitting over `U⁺(F)`, extended by `1`. -/
abbrev sPlus : rationalPoints G → Cover hζ S := splitFun hζ S (injOn_posRoots q M)

/-- The splitting over `U⁻(F)`, extended by `1`. -/
abbrev sMinus : rationalPoints G → Cover hζ S := splitFun hζ S (injOn_negRoots q M)

theorem sPlus_mul {g g' : rationalPoints G} (hg : g ∈ rootSubgroupPoints q M (posRoots q))
    (hg' : g' ∈ rootSubgroupPoints q M (posRoots q)) :
    sPlus hζ S (g * g') = sPlus hζ S g * sPlus hζ S g' :=
  splitFun_mul hζ S _ hg hg'

theorem sMinus_mul {g g' : rationalPoints G} (hg : g ∈ rootSubgroupPoints q M (negRoots q))
    (hg' : g' ∈ rootSubgroupPoints q M (negRoots q)) :
    sMinus hζ S (g * g') = sMinus hζ S g * sMinus hζ S g' :=
  splitFun_mul hζ S _ hg hg'

theorem sPlus_rootPoint {α : q.pinning.rootIndex} (hα : α ∈ posRoots q) (t : F) :
    sPlus hζ S (rootPoint q M α t) = rootLift hζ S α t :=
  splitFun_rootPoint hζ S _ hα t

theorem sMinus_rootPoint {α : q.pinning.rootIndex} (hα : α ∈ negRoots q) (t : F) :
    sMinus hζ S (rootPoint q M α t) = rootLift hζ S α t :=
  splitFun_rootPoint hζ S _ hα t

theorem rightHom_sPlus {g : rationalPoints G} (hg : g ∈ rootSubgroupPoints q M (posRoots q)) :
    (extension hζ S).rightHom (sPlus hζ S g) = g :=
  rightHom_splitFun hζ S _ hg

theorem rightHom_sMinus {g : rationalPoints G} (hg : g ∈ rootSubgroupPoints q M (negRoots q)) :
    (extension hζ S).rightHom (sMinus hζ S g) = g :=
  rightHom_splitFun hζ S _ hg

theorem sPlus_prod_ofFn {m : ℕ} (f : Fin m → q.pinning.rootIndex) (hf : ∀ r, f r ∈ posRoots q)
    (a : Fin m → F) :
    sPlus hζ S (List.ofFn fun r => rootPoint q M (f r) (a r)).prod =
      (List.ofFn fun r => rootLift hζ S (f r) (a r)).prod :=
  splitFun_prod_ofFn hζ S _ f hf a

theorem sMinus_prod_ofFn {m : ℕ} (f : Fin m → q.pinning.rootIndex) (hf : ∀ r, f r ∈ negRoots q)
    (a : Fin m → F) :
    sMinus hζ S (List.ofFn fun r => rootPoint q M (f r) (a r)).prod =
      (List.ofFn fun r => rootLift hζ S (f r) (a r)).prod :=
  splitFun_prod_ofFn hζ S _ f hf a

/-- The big cell `Ω = U⁻(F) T(F) U⁺(F)` of `G(F)`: the image of the big-cell map. -/
abbrev bigCell : Set (rationalPoints G) :=
  Set.range (bigCellPoint q M (negOrder q) (posOrder q))

omit [NeZero n] in
theorem bigCellPoint_injective :
    Function.Injective (bigCellPoint q M (negOrder q) (posOrder q)) := by
  let := pointTopology G
  let := torusPointTopology p
  have := isOpenUnits_localField (F := F)
  exact (isOpenEmbedding_bigCellPoint q M _ _).injective

open Classical in
/-- The section over the big cell extended to `G(F)` by the value `1` outside the cell. It sends
`v t u` (`v ∈ U⁻(F)`, `t ∈ T(F)`, `u ∈ U⁺(F)`) to `s⁻(v) · t̃ · s⁺(u)`, where `t̃` is the
image of the distinguished section of the torus cover. -/
def sigma (g : rationalPoints G) : Cover hζ S :=
  if hg : g ∈ bigCell (q := q) (M := M) then
    bigCellLift hζ S (negOrder q) (posOrder q) hg.choose
  else 1

theorem sigma_bigCellPoint
    (x : (Fin (negList q).length → F) × rationalPoints p.torus.toGrp ×
      (Fin (posList q).length → F)) :
    sigma hζ S (bigCellPoint q M (negOrder q) (posOrder q) x) =
      bigCellLift hζ S (negOrder q) (posOrder q) x := by
  have hg : bigCellPoint q M (negOrder q) (posOrder q) x ∈ bigCell (q := q) (M := M) := ⟨x, rfl⟩
  rw [sigma, dite_eq_left hg, bigCellPoint_injective hg.choose_spec]

theorem bigCellLift_eq
    (x : (Fin (negList q).length → F) × rationalPoints p.torus.toGrp ×
      (Fin (posList q).length → F)) :
    bigCellLift hζ S (negOrder q) (posOrder q) x =
      sMinus hζ S (List.ofFn fun r => rootPoint q M (negOrder q r) (x.1 r)).prod *
        sectionLift hζ S x.2.1 *
        sPlus hζ S (List.ofFn fun r => rootPoint q M (posOrder q r) (x.2.2 r)).prod := by
  rw [sMinus_prod_ofFn hζ S _ (fun r => (negOrder q r).2),
    sPlus_prod_ofFn hζ S _ (fun r => (posOrder q r).2)]
  rfl

/-- **The section on the big cell.** For `v ∈ U⁻(F)`, `t ∈ T(F)` and `u ∈ U⁺(F)` the product
`v t u` lies in the big cell and `σ(v t u) = s⁻(v) · t̃ · s⁺(u)`. -/
theorem sigma_cell {V U : rationalPoints G} (hV : V ∈ rootSubgroupPoints q M (negRoots q))
    (t : rationalPoints p.torus.toGrp) (hU : U ∈ rootSubgroupPoints q M (posRoots q)) :
    V * torusMap (p.derivedCoverChoice d π h) t * U ∈ bigCell (q := q) (M := M) ∧
      sigma hζ S (V * torusMap (p.derivedCoverChoice d π h) t * U) =
        sMinus hζ S V * sectionLift hζ S t * sPlus hζ S U := by
  obtain ⟨a, rfl⟩ := exists_eq_prod_negOrder q M hV
  obtain ⟨b, rfl⟩ := exists_eq_prod_posOrder q M hU
  have e : bigCellPoint q M (negOrder q) (posOrder q) (a, t, b) =
      (List.ofFn fun r => rootPoint q M (negOrder q r) (a r)).prod *
        torusMap (p.derivedCoverChoice d π h) t *
        (List.ofFn fun r => rootPoint q M (posOrder q r) (b r)).prod := rfl
  refine ⟨⟨(a, t, b), e⟩, ?_⟩
  rw [← e, sigma_bigCellPoint, bigCellLift_eq]

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
/-- Every point of the big cell is a product `v t u`. -/
theorem exists_of_mem_bigCell {g : rationalPoints G} (hg : g ∈ bigCell (q := q) (M := M)) :
    ∃ V ∈ rootSubgroupPoints q M (negRoots q), ∃ t : rationalPoints p.torus.toGrp,
      ∃ U ∈ rootSubgroupPoints q M (posRoots q),
        g = V * torusMap (p.derivedCoverChoice d π h) t * U := by
  obtain ⟨⟨a, t, b⟩, rfl⟩ := hg
  exact ⟨_, prod_ofFn_rootPoint_mem q M _ (fun r => (negOrder q r).2) a, t, _,
    prod_ofFn_rootPoint_mem q M _ (fun r => (posOrder q r).2) b, rfl⟩

/-- On the big cell, `σ` lies over the identity. -/
theorem rightHom_sigma {g : rationalPoints G} (hg : g ∈ bigCell (q := q) (M := M)) :
    (extension hζ S).rightHom (sigma hζ S g) = g := by
  obtain ⟨V, hV, t, U, hU, rfl⟩ := exists_of_mem_bigCell hg
  rw [(sigma_cell hζ S hV t hU).2, map_mul, map_mul, rightHom_sMinus hζ S hV,
    rightHom_sPlus hζ S hU, rightHom_sectionLift]

/-- **Left `U⁻(F)`-equivariance.** -/
theorem sigma_mul_left {v g : rationalPoints G} (hv : v ∈ rootSubgroupPoints q M (negRoots q))
    (hg : g ∈ bigCell (q := q) (M := M)) :
    v * g ∈ bigCell (q := q) (M := M) ∧ sigma hζ S (v * g) = sMinus hζ S v * sigma hζ S g := by
  obtain ⟨V, hV, t, U, hU, rfl⟩ := exists_of_mem_bigCell hg
  have e : v * (V * torusMap (p.derivedCoverChoice d π h) t * U) =
      (v * V) * torusMap (p.derivedCoverChoice d π h) t * U := by group
  rw [e, (sigma_cell hζ S hV t hU).2]
  refine ⟨(sigma_cell hζ S (mul_mem hv hV) t hU).1, ?_⟩
  rw [(sigma_cell hζ S (mul_mem hv hV) t hU).2, sMinus_mul hζ S hv hV]
  group

/-- **Right `U⁺(F)`-equivariance.** -/
theorem sigma_mul_right {g u : rationalPoints G} (hg : g ∈ bigCell (q := q) (M := M))
    (hu : u ∈ rootSubgroupPoints q M (posRoots q)) :
    g * u ∈ bigCell (q := q) (M := M) ∧ sigma hζ S (g * u) = sigma hζ S g * sPlus hζ S u := by
  obtain ⟨V, hV, t, U, hU, rfl⟩ := exists_of_mem_bigCell hg
  have e : V * torusMap (p.derivedCoverChoice d π h) t * U * u =
      V * torusMap (p.derivedCoverChoice d π h) t * (U * u) := by group
  rw [e, (sigma_cell hζ S hV t hU).2]
  refine ⟨(sigma_cell hζ S hV t (mul_mem hU hu)).1, ?_⟩
  rw [(sigma_cell hζ S hV t (mul_mem hU hu)).2, sPlus_mul hζ S hU hu]
  group

/-- The splitting over `U⁻(F)` is compatible with conjugation by the image of any element of the
cover over a point of `T(F)`. -/
theorem sMinus_torus_conj (Y : Cover hζ S) (t : rationalPoints p.torus.toGrp)
    (hY : (extension hζ S).rightHom Y = torusMap (p.derivedCoverChoice d π h) t)
    {v : rationalPoints G} (hv : v ∈ rootSubgroupPoints q M (negRoots q)) :
    sMinus hζ S (torusMap (p.derivedCoverChoice d π h) t * v *
      (torusMap (p.derivedCoverChoice d π h) t)⁻¹) = Y * sMinus hζ S v * Y⁻¹ :=
  conj_eq_of_mult hζ S (fun _ ha _ hb => sMinus_mul hζ S ha hb)
    (fun _ ha => rightHom_splitFun hζ S _ ha) Y hY
    (fun _ ha => torusMap_conj_mem hζ S _ t ha) hv

/-- The splitting over `U⁺(F)` is compatible with conjugation by the image of any element of the
cover over a point of `T(F)`. -/
theorem sPlus_torus_conj (Y : Cover hζ S) (t : rationalPoints p.torus.toGrp)
    (hY : (extension hζ S).rightHom Y = torusMap (p.derivedCoverChoice d π h) t)
    {u : rationalPoints G} (hu : u ∈ rootSubgroupPoints q M (posRoots q)) :
    sPlus hζ S (torusMap (p.derivedCoverChoice d π h) t * u *
      (torusMap (p.derivedCoverChoice d π h) t)⁻¹) = Y * sPlus hζ S u * Y⁻¹ :=
  conj_eq_of_mult hζ S (fun _ ha _ hb => sPlus_mul hζ S ha hb)
    (fun _ ha => rightHom_splitFun hζ S _ ha) Y hY
    (fun _ ha => torusMap_conj_mem hζ S _ t ha) hu

/-- **Left equivariance under `n`-th powers of `T(F)`.** -/
theorem sigma_torus_mul {t₀ : rationalPoints p.torus.toGrp}
    (ht₀ : t₀ ∈ TorusSymbol.powerSubgroup p.torus n) {g : rationalPoints G}
    (hg : g ∈ bigCell (q := q) (M := M)) :
    torusMap (p.derivedCoverChoice d π h) t₀ * g ∈ bigCell (q := q) (M := M) ∧
      sigma hζ S (torusMap (p.derivedCoverChoice d π h) t₀ * g) =
        sectionLift hζ S t₀ * sigma hζ S g := by
  obtain ⟨V, hV, t, U, hU, rfl⟩ := exists_of_mem_bigCell hg
  set T₀ := torusMap (p.derivedCoverChoice d π h) t₀
  have hV' : T₀ * V * T₀⁻¹ ∈ rootSubgroupPoints q M (negRoots q) :=
    torusMap_conj_mem hζ S _ t₀ hV
  have e : T₀ * (V * torusMap (p.derivedCoverChoice d π h) t * U) =
      (T₀ * V * T₀⁻¹) * torusMap (p.derivedCoverChoice d π h) (t₀ * t) * U := by
    rw [show torusMap (p.derivedCoverChoice d π h) (t₀ * t) =
      T₀ * torusMap (p.derivedCoverChoice d π h) t from map_mul _ t₀ t]
    group
  rw [e, (sigma_cell hζ S hV t hU).2]
  refine ⟨(sigma_cell hζ S hV' _ hU).1, ?_⟩
  rw [(sigma_cell hζ S hV' _ hU).2, sMinus_torus_conj hζ S (sectionLift hζ S t₀) t₀
    (rightHom_sectionLift hζ S t₀) hV, sectionLift_mul_of_mem_left hζ S ht₀]
  group

/-! ### The rank-one exchange on the big cell -/

/-- **Left multiplication by `x_i(c)`.** Let `i` be a simple root and let
`v ∈ U⁻(F)`, `t ∈ T(F)`, and `u ∈ U⁺(F)`. Suppose `v · x_{-i}(-b) ∈ U_{Φ⁻ ∖ {-i}}(F)`
and `1 + bc` is the `n`-th power of a unit `z ∈ Fˣ`. Then `x_i(c) v t u` lies in the big cell and
`σ(x_i(c) v t u) = x̃_i(c) σ(v t u)`. -/
theorem sigma_rootLift_mul (i : q.pinning.base.support) {V U : rationalPoints G}
    (hV : V ∈ rootSubgroupPoints q M (negRoots q)) (t : rationalPoints p.torus.toGrp)
    (hU : U ∈ rootSubgroupPoints q M (posRoots q)) {b c : F}
    (hb : V * rootPoint q M (negIndex q.pinning.rootDatum i) (-b) ∈
      rootSubgroupPoints q M (negMinus q i))
    (z : Fˣ) (hz : 1 + b * c = ((z ^ n : Fˣ) : F)) :
    rootPoint q M i c * (V * torusMap (p.derivedCoverChoice d π h) t * U) ∈
        bigCell (q := q) (M := M) ∧
      sigma hζ S (rootPoint q M i c * (V * torusMap (p.derivedCoverChoice d π h) t * U)) =
        rootLift hζ S i c * sigma hζ S (V * torusMap (p.derivedCoverChoice d π h) t * U) := by
  set T := torusMap (p.derivedCoverChoice d π h)
  set ni : q.pinning.rootIndex := negIndex q.pinning.rootDatum i
  set τ := TorusSymbol.cocharacterPoint (p.rootDatum.coroot (q.simpleEquiv i : p.rootIndex))
    (z ^ n)
  set w := 1 + b * c
  set V' := V * rootPoint q M ni (-b)
  have hni : ni ∈ negRoots q := by
    change ¬ q.pinning.base.IsPos (q.pinning.rootDatum.reflectionPerm i i)
    have e2 : q.pinning.base.height (q.pinning.rootDatum.reflectionPerm i i) =
        -q.pinning.base.height (i : q.pinning.rootIndex) :=
      q.pinning.base.height_reflectionPerm_self _
    rw [q.pinning.base.isPos_iff, e2, RootPairing.Base.height_one_of_mem_support i.2]
    omega
  have hi : (i : q.pinning.rootIndex) ∈ posRoots q := RootPairing.Base.isPos_of_mem_support i.2
  have hτ : τ ∈ TorusSymbol.powerSubgroup p.torus n :=
    TorusSymbol.mem_powerSubgroup.mpr
      ⟨TorusSymbol.cocharacterPoint (p.rootDatum.coroot (q.simpleEquiv i : p.rootIndex)) z,
        (map_pow _ _ _).symm⟩
  have hVV : V = V' * rootPoint q M ni b := by
    rw [mul_assoc, ← rootPoint_add, neg_add_cancel, rootPoint_zero, mul_one]
  have hmono : rootSubgroupPoints q M (negMinus q i) ≤ rootSubgroupPoints q M (negRoots q) :=
    rootSubgroupPoints_mono M fun _ ha => ha.1
  have hV'' : rootPoint q M i c * V' * (rootPoint q M i c)⁻¹ ∈
      rootSubgroupPoints q M (negMinus q i) :=
    rootPoint_simple_conj_mem_negMinus M i c hb
  have hX : (T t)⁻¹ * rootPoint q M i (c / w) * ((T t)⁻¹)⁻¹ ∈
      rootSubgroupPoints q M (posRoots q) :=
    torusMap_inv_conj_mem hζ S _ t (rootPoint_mem q M hi _)
  have hL : rootPoint q M i c * V' * (rootPoint q M i c)⁻¹ * rootPoint q M ni (b / w) ∈
      rootSubgroupPoints q M (negRoots q) :=
    mul_mem (hmono hV'') (rootPoint_mem q M hni _)
  have hR : (T t)⁻¹ * rootPoint q M i (c / w) * ((T t)⁻¹)⁻¹ * U ∈
      rootSubgroupPoints q M (posRoots q) :=
    mul_mem hX hU
  have hrank : rootPoint q M i c * rootPoint q M ni b =
      rootPoint q M ni (b / w) * T τ * rootPoint q M i (c / w) :=
    rootPoint_mul_opposite hζ S i z hz
  have key : rootPoint q M i c * (V * T t * U) =
      (rootPoint q M i c * V' * (rootPoint q M i c)⁻¹ * rootPoint q M ni (b / w)) * T (τ * t) *
        ((T t)⁻¹ * rootPoint q M i (c / w) * ((T t)⁻¹)⁻¹ * U) := by
    rw [show T (τ * t) = T τ * T t from map_mul _ τ t]
    calc rootPoint q M i c * (V * T t * U)
        = rootPoint q M i c * V' * (rootPoint q M i c)⁻¹ *
            (rootPoint q M i c * rootPoint q M ni b) * T t * U := by rw [hVV]; group
      _ = _ := by rw [hrank]; group
  rw [key]
  refine ⟨(sigma_cell hζ S hL _ hR).1, ?_⟩
  rw [(sigma_cell hζ S hL _ hR).2, (sigma_cell hζ S hV t hU).2,
    sMinus_mul hζ S (hmono hV'') (rootPoint_mem q M hni _),
    sPlus_mul hζ S hX hU, sectionLift_mul_of_mem_left hζ S hτ,
    sMinus_rootPoint hζ S hni]
  have h1 : sMinus hζ S (rootPoint q M i c * V' * (rootPoint q M i c)⁻¹) =
      rootLift hζ S i c * sMinus hζ S V' * (rootLift hζ S i c)⁻¹ :=
    conj_eq_of_mult hζ S (Ψ := negMinus q i)
      (fun _ ha _ hb => sMinus_mul hζ S (hmono ha) (hmono hb))
      (fun _ ha => rightHom_splitFun hζ S _ (hmono ha)) _ (rightHom_rootLift hζ S _ _)
      (fun _ ha => rootPoint_simple_conj_mem_negMinus M i c ha) hb
  have h2 : sPlus hζ S ((T t)⁻¹ * rootPoint q M i (c / w) * ((T t)⁻¹)⁻¹) =
      (sectionLift hζ S t)⁻¹ * rootLift hζ S i (c / w) * ((sectionLift hζ S t)⁻¹)⁻¹ := by
    rw [conj_eq_of_mult hζ S (Ψ := posRoots q)
      (fun _ ha _ hb => sPlus_mul hζ S ha hb)
      (fun _ ha => rightHom_splitFun hζ S _ ha) (sectionLift hζ S t)⁻¹ (y := (T t)⁻¹)
      (by rw [map_inv, rightHom_sectionLift])
      (fun _ ha => torusMap_inv_conj_mem hζ S _ t ha)
      (rootPoint_mem q M hi _), sPlus_rootPoint hζ S hi]
  have h3 : sMinus hζ S V = sMinus hζ S V' * rootLift hζ S ni b := by
    rw [hVV, sMinus_mul hζ S (hmono hb) (rootPoint_mem q M hni _),
      sMinus_rootPoint hζ S hni]
  have hrank' : rootLift hζ S i c * rootLift hζ S ni b =
      rootLift hζ S ni (b / w) * sectionLift hζ S τ * rootLift hζ S i (c / w) :=
    rootLift_mul_opposite hζ S i z hz
  rw [h1, h2, h3]
  calc rootLift hζ S i c * sMinus hζ S V' * (rootLift hζ S i c)⁻¹ * rootLift hζ S ni (b / w) *
        (sectionLift hζ S τ * sectionLift hζ S t) *
        ((sectionLift hζ S t)⁻¹ * rootLift hζ S i (c / w) * ((sectionLift hζ S t)⁻¹)⁻¹ *
          sPlus hζ S U)
      = rootLift hζ S i c * sMinus hζ S V' * (rootLift hζ S i c)⁻¹ *
          (rootLift hζ S ni (b / w) * sectionLift hζ S τ * rootLift hζ S i (c / w)) *
          sectionLift hζ S t * sPlus hζ S U := by group
    _ = rootLift hζ S i c * sMinus hζ S V' * (rootLift hζ S i c)⁻¹ *
          (rootLift hζ S i c * rootLift hζ S ni b) * sectionLift hζ S t * sPlus hζ S U := by
        rw [hrank']
    _ = _ := by group

/-- **Right multiplication by `x_{-i}(e)`.** Let `i` be a simple root and let
`v ∈ U⁻(F)`, `t ∈ T(F)`, and `u ∈ U⁺(F)`. Suppose `x_i(-a) · u ∈ U_{Φ⁺ ∖ {i}}(F)`
and `1 + ea` is the `n`-th power of a unit `z ∈ Fˣ`. Then `v t u x_{-i}(e)` lies in the big cell and
`σ(v t u x_{-i}(e)) = σ(v t u) x̃_{-i}(e)`. -/
theorem sigma_mul_rootLift (i : q.pinning.base.support) {V U : rationalPoints G}
    (hV : V ∈ rootSubgroupPoints q M (negRoots q)) (t : rationalPoints p.torus.toGrp)
    (hU : U ∈ rootSubgroupPoints q M (posRoots q)) {a e : F}
    (ha : rootPoint q M i (-a) * U ∈ rootSubgroupPoints q M (posMinus q i))
    (z : Fˣ) (hz : 1 + e * a = ((z ^ n : Fˣ) : F)) :
    V * torusMap (p.derivedCoverChoice d π h) t * U *
        rootPoint q M (negIndex q.pinning.rootDatum i) e ∈ bigCell (q := q) (M := M) ∧
      sigma hζ S (V * torusMap (p.derivedCoverChoice d π h) t * U *
          rootPoint q M (negIndex q.pinning.rootDatum i) e) =
        sigma hζ S (V * torusMap (p.derivedCoverChoice d π h) t * U) *
          rootLift hζ S (negIndex q.pinning.rootDatum i) e := by
  set T := torusMap (p.derivedCoverChoice d π h)
  set ni : q.pinning.rootIndex := negIndex q.pinning.rootDatum i
  set τ := TorusSymbol.cocharacterPoint (p.rootDatum.coroot (q.simpleEquiv i : p.rootIndex))
    (z ^ n)
  set w := 1 + e * a
  set U' := rootPoint q M i (-a) * U
  have hni : ni ∈ negRoots q := by
    change ¬ q.pinning.base.IsPos (q.pinning.rootDatum.reflectionPerm i i)
    have e2 : q.pinning.base.height (q.pinning.rootDatum.reflectionPerm i i) =
        -q.pinning.base.height (i : q.pinning.rootIndex) :=
      q.pinning.base.height_reflectionPerm_self _
    rw [q.pinning.base.isPos_iff, e2, RootPairing.Base.height_one_of_mem_support i.2]
    omega
  have hi : (i : q.pinning.rootIndex) ∈ posRoots q := RootPairing.Base.isPos_of_mem_support i.2
  have hτ : τ ∈ TorusSymbol.powerSubgroup p.torus n :=
    TorusSymbol.mem_powerSubgroup.mpr
      ⟨TorusSymbol.cocharacterPoint (p.rootDatum.coroot (q.simpleEquiv i : p.rootIndex)) z,
        (map_pow _ _ _).symm⟩
  have hUU : U = rootPoint q M i a * U' := by
    rw [← mul_assoc, ← rootPoint_add, add_neg_cancel, rootPoint_zero, one_mul]
  have hmono : rootSubgroupPoints q M (posMinus q i) ≤ rootSubgroupPoints q M (posRoots q) :=
    rootSubgroupPoints_mono M fun _ ha => ha.1
  have hU'' : rootPoint q M ni (-e) * U' * (rootPoint q M ni (-e))⁻¹ ∈
      rootSubgroupPoints q M (posMinus q i) :=
    rootPoint_negSimple_conj_mem_posMinus M i (-e) ha
  have hX : T t * rootPoint q M ni (e / w) * (T t)⁻¹ ∈ rootSubgroupPoints q M (negRoots q) :=
    torusMap_conj_mem hζ S _ _ (rootPoint_mem q M hni _)
  have hL : V * (T t * rootPoint q M ni (e / w) * (T t)⁻¹) ∈
      rootSubgroupPoints q M (negRoots q) :=
    mul_mem hV hX
  have hR : rootPoint q M i (a / w) *
      (rootPoint q M ni (-e) * U' * (rootPoint q M ni (-e))⁻¹) ∈
      rootSubgroupPoints q M (posRoots q) :=
    mul_mem (rootPoint_mem q M hi _) (hmono hU'')
  have hrank : rootPoint q M i a * rootPoint q M ni e =
      rootPoint q M ni (e / w) * T τ * rootPoint q M i (a / w) :=
    rootPoint_mul_opposite hζ S i (b := e) (c := a) z hz
  have hneg : rootPoint q M ni (-e) = (rootPoint q M ni e)⁻¹ := rootPoint_neg M ni e
  have key : V * T t * U * rootPoint q M ni e =
      (V * (T t * rootPoint q M ni (e / w) * (T t)⁻¹)) * T (t * τ) *
        (rootPoint q M i (a / w) * (rootPoint q M ni (-e) * U' * (rootPoint q M ni (-e))⁻¹)) := by
    rw [show T (t * τ) = T t * T τ from map_mul _ t τ, hneg]
    calc V * T t * U * rootPoint q M ni e
        = V * T t * (rootPoint q M i a * rootPoint q M ni e) *
            ((rootPoint q M ni e)⁻¹ * U' * rootPoint q M ni e) := by rw [hUU]; group
      _ = _ := by rw [hrank]; group
  rw [key]
  refine ⟨(sigma_cell hζ S hL _ hR).1, ?_⟩
  rw [(sigma_cell hζ S hL _ hR).2, (sigma_cell hζ S hV t hU).2,
    sMinus_mul hζ S hV hX, sPlus_mul hζ S (rootPoint_mem q M hi _) (hmono hU''),
    sectionLift_mul_of_mem_right hζ S _ hτ, sPlus_rootPoint hζ S hi,
    sMinus_torus_conj hζ S (sectionLift hζ S t) t (rightHom_sectionLift hζ S t)
      (rootPoint_mem q M hni _), sMinus_rootPoint hζ S hni]
  have h1 : sPlus hζ S (rootPoint q M ni (-e) * U' * (rootPoint q M ni (-e))⁻¹) =
      rootLift hζ S ni (-e) * sPlus hζ S U' * (rootLift hζ S ni (-e))⁻¹ :=
    conj_eq_of_mult hζ S (Ψ := posMinus q i)
      (fun _ ha _ hb => sPlus_mul hζ S (hmono ha) (hmono hb))
      (fun _ ha => rightHom_splitFun hζ S _ (hmono ha)) _ (rightHom_rootLift hζ S _ _)
      (fun _ ha => rootPoint_negSimple_conj_mem_posMinus M i (-e) ha) ha
  have h3 : sPlus hζ S U = rootLift hζ S i a * sPlus hζ S U' := by
    rw [hUU, sPlus_mul hζ S (rootPoint_mem q M hi _) (hmono ha), sPlus_rootPoint hζ S hi]
  have hrank' : rootLift hζ S i a * rootLift hζ S ni e =
      rootLift hζ S ni (e / w) * sectionLift hζ S τ * rootLift hζ S i (a / w) :=
    rootLift_mul_opposite hζ S i (b := e) (c := a) z hz
  rw [h1, h3, rootLift_neg]
  calc sMinus hζ S V * (sectionLift hζ S t * rootLift hζ S ni (e / w) * (sectionLift hζ S t)⁻¹) *
        (sectionLift hζ S t * sectionLift hζ S τ) *
        (rootLift hζ S i (a / w) *
          ((rootLift hζ S ni e)⁻¹ * sPlus hζ S U' * ((rootLift hζ S ni e)⁻¹)⁻¹))
      = sMinus hζ S V * sectionLift hζ S t *
          (rootLift hζ S ni (e / w) * sectionLift hζ S τ * rootLift hζ S i (a / w)) *
          ((rootLift hζ S ni e)⁻¹ * sPlus hζ S U' * ((rootLift hζ S ni e)⁻¹)⁻¹) := by group
    _ = sMinus hζ S V * sectionLift hζ S t * (rootLift hζ S i a * rootLift hζ S ni e) *
          ((rootLift hζ S ni e)⁻¹ * sPlus hζ S U' * ((rootLift hζ S ni e)⁻¹)⁻¹) := by
        rw [hrank']
    _ = _ := by group

end Langlands.Covering.BrylinskiDeligne.LocalSplitCover
