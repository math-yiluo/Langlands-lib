import Langlands.Covering.BrylinskiDeligne.SymbolSplitCoverAlgebra
import Langlands.Covering.BrylinskiDeligne.LocalSplitCoverLocal

/-! # The big-cell section of the push-out along a symbol of bounded exponent

Let `Cover sym S` be the push-out along `sym : ExponentSymbol F A n` of a cover `S` of `G(F)` by
`K₂(F)` (module `Langlands.Covering.BrylinskiDeligne.SymbolSplitCover`). This module defines the
section `σ = sigma sym S : G(F) → Cover sym S`: on the big cell `Ω = U⁻(F) T(F) U⁺(F)` it is
given by the splittings over the unipotent radicals and the distinguished section of the torus
cover, and it is `1` outside `Ω`. It proves the equivariance properties of `σ` that hold exactly.

* `splitFun`, `eqOn_rootSubgroupPoints`, `conj_eq_of_mult`: the splitting over `U_Ψ(F)`
  extended by `1`, uniqueness of maps multiplicative on `U_Ψ(F)` over the inclusion, and their
  compatibility with conjugation.
* `sPlus`, `sMinus`: the splittings `s⁺`, `s⁻` over `U⁺(F)` and `U⁻(F)`.
* `bigCell`, `bigCellPoint_injective`, `sigma`, `sigma_cell`: the big cell, the section, and
  `σ(v t u) = s⁻(v) · t̃ · s⁺(u)`.
* `sigma_mul_left`, `sigma_mul_right`, `sigma_torus_mul`: `σ(v g) = s⁻(v) σ(g)`,
  `σ(g u) = σ(g) s⁺(u)`, and `σ(t₀ g) = t̃₀ σ(g)` for `t₀` an `n`-th power in `T(F)`.
* `sigma_rootLift_mul`, `sigma_mul_rootLift`: the rank-one exchanges across the walls of the big
  cell, `σ(x_i(c) g) = x̃_i(c) σ(g)` and `σ(g x_{-i}(e)) = σ(g) x̃_{-i}(e)` when the relevant
  `1 + bc` is an `n`-th power.

The orders of the positive and negative roots and the ordered-product decompositions of `U^±(F)`
(`posOrder`, `negOrder`, `exists_eq_prod_posOrder`, `exists_eq_prod_negOrder`, `injOn_posRoots`,
`injOn_negRoots`) are in `Langlands.Covering.BrylinskiDeligne.LocalSplitCoverSigma`.
-/

noncomputable section

universe u v w

open AlgebraicGeometry CategoryTheory Topology Filter
open Langlands.GroupScheme Langlands.GroupScheme.SplitExistence Langlands.GroupTheory
  Langlands.KTheory

namespace Langlands.Covering.BrylinskiDeligne.SymbolSplitCover

open SplitK2Cover SplitCoverFullSteinbergRootData SplitReductiveCoverAssembly LocalSplitCover
open scoped CategoryTheory.MonObj

set_option autoImplicit false

private local instance {k : Type u} [Field k] {G D C : GroupScheme (Spec (CommRingCat.of k))}
    [IsAffineHom G.X.hom] [IsAffineHom C.X.hom] {p : SplitPinning G} {d : D ⟶ G} {π : C ⟶ D}
    {h : IsSimplyConnectedDerivedCover d π} (q : p.DerivedCoverPinning d π h) :
    q.pinning.rootDatum.IsReduced :=
  q.pinning.isReduced


/-! ### Splittings over unipotent subgroups -/

variable {F : Type u} [Field F] [TopologicalSpace F] {A : Type w} [CommGroup A] {n : ℕ}
  (sym : ExponentSymbol F A n)
  {G D C : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom] [IsAffineHom C.X.hom]
  {p : SplitPinning G} {d : D ⟶ G} {π : C ⟶ D} {h : IsSimplyConnectedDerivedCover d π}
  {q : p.DerivedCoverPinning d π h} {CD : ChevalleyLieData q.pinning.rootDatum q.pinning.base}
  {M : CD.toChevalleyData.ChevGroup F} {Q : WeylInvariantQuadraticForm p}
  {δ : BisectorDatum p Q} {E : Type v} [Group E] (S : SteinbergTorusCover q M δ E)

/-- The root lifts invert under negation of the parameter. -/
theorem rootLift_neg (α : q.pinning.rootIndex) (s : F) :
    rootLift sym S α (-s) = (rootLift sym S α s)⁻¹ := by
  refine eq_inv_of_mul_eq_one_left ?_
  rw [← rootLift_add, neg_add_cancel, rootLift_zero]

include sym S in
/-- **Torus conjugation in `G(F)`.** Conjugation by a point of `T(F)` scales the parameter of a
root point. -/
theorem torusMap_conj_rootPoint (t : rationalPoints p.torus.toGrp) (α : q.pinning.rootIndex)
    (s : F) : ∃ c : F, torusMap (p.derivedCoverChoice d π h) t * rootPoint q M α s *
      (torusMap (p.derivedCoverChoice d π h) t)⁻¹ = rootPoint q M α c := by
  have e := congrArg (extension sym S).rightHom (torusLift_conj_rootLift sym S
    (SymbolTorusCover.sectionMap sym p.isSplitTorus δ.bisector t) α s)
  rw [map_mul, map_mul, map_inv, rightHom_torusLift, rightHom_rootLift, rightHom_rootLift,
    SymbolTorusCover.rightHom_sectionMap] at e
  exact ⟨_, e⟩

include sym S in
/-- `T(F)` normalizes `U_Ψ(F)`. -/
theorem torusMap_conj_mem (Ψ : Set q.pinning.rootIndex) (t : rationalPoints p.torus.toGrp)
    {g : rationalPoints G} (hg : g ∈ rootSubgroupPoints q M Ψ) :
    torusMap (p.derivedCoverChoice d π h) t * g * (torusMap (p.derivedCoverChoice d π h) t)⁻¹ ∈
      rootSubgroupPoints q M Ψ := by
  refine conj_mem_rootSubgroupPoints M (fun α hα s => ?_) hg
  obtain ⟨c, hc⟩ := torusMap_conj_rootPoint sym S t α s
  rw [hc]
  exact rootPoint_mem q M hα c

include sym S in
/-- `T(F)` normalizes `U_Ψ(F)`: conjugation by the inverse. -/
theorem torusMap_inv_conj_mem (Ψ : Set q.pinning.rootIndex) (t : rationalPoints p.torus.toGrp)
    {g : rationalPoints G} (hg : g ∈ rootSubgroupPoints q M Ψ) :
    (torusMap (p.derivedCoverChoice d π h) t)⁻¹ * g *
        ((torusMap (p.derivedCoverChoice d π h) t)⁻¹)⁻¹ ∈ rootSubgroupPoints q M Ψ := by
  have h0 := torusMap_conj_mem sym S Ψ (t⁻¹ : rationalPoints p.torus.toGrp) hg
  rwa [show torusMap (p.derivedCoverChoice d π h) (t⁻¹ : rationalPoints p.torus.toGrp) =
    (torusMap (p.derivedCoverChoice d π h) t)⁻¹ from map_inv _ t] at h0

include sym S in
/-- **The rank-one exchange in `G(F)`.** -/
theorem rootPoint_mul_opposite (i : q.pinning.base.support) {b c : F} (z : Fˣ)
    (hz : 1 + b * c = ((z ^ n : Fˣ) : F)) :
    rootPoint q M i c * rootPoint q M (negIndex q.pinning.rootDatum i) b =
      rootPoint q M (negIndex q.pinning.rootDatum i) (b / (1 + b * c)) *
        torusMap (p.derivedCoverChoice d π h) (TorusSymbol.cocharacterPoint
          (p.rootDatum.coroot (q.simpleEquiv i : p.rootIndex)) (z ^ n)) *
        rootPoint q M i (c / (1 + b * c)) := by
  have e := congrArg (extension sym S).rightHom (rootLift_mul_opposite sym S i z hz)
  simpa only [map_mul, rightHom_rootLift, rightHom_sectionLift] using e

section Split

variable {Ψ : Set q.pinning.rootIndex}
  (hinj : Set.InjOn (steinbergPoints q M)
    (steinbergRootSubgroup F (chevalleySteinbergData CD .atLeastTwo) Ψ))

open Classical in
/-- The splitting over `U_Ψ(F)`, extended by `1` outside `U_Ψ(F)`. -/
def splitFun (g : rationalPoints G) : Cover sym S :=
  if hg : g ∈ rootSubgroupPoints q M Ψ then unipotentSplitting sym S hinj ⟨g, hg⟩ else 1

theorem splitFun_of_mem {g : rationalPoints G} (hg : g ∈ rootSubgroupPoints q M Ψ) :
    splitFun sym S hinj g = unipotentSplitting sym S hinj ⟨g, hg⟩ :=
  dite_eq_left hg

theorem splitFun_mul {g g' : rationalPoints G} (hg : g ∈ rootSubgroupPoints q M Ψ)
    (hg' : g' ∈ rootSubgroupPoints q M Ψ) :
    splitFun sym S hinj (g * g') = splitFun sym S hinj g * splitFun sym S hinj g' := by
  rw [splitFun_of_mem sym S hinj (mul_mem hg hg'), splitFun_of_mem sym S hinj hg,
    splitFun_of_mem sym S hinj hg', ← map_mul]
  rfl

theorem splitFun_one : splitFun sym S hinj 1 = 1 := by
  rw [splitFun_of_mem sym S hinj (one_mem _)]
  exact map_one _

theorem rightHom_splitFun {g : rationalPoints G} (hg : g ∈ rootSubgroupPoints q M Ψ) :
    (extension sym S).rightHom (splitFun sym S hinj g) = g := by
  rw [splitFun_of_mem sym S hinj hg]
  exact SplitK2CoverPushout.rightHom_unipotentSplitting S _ hinj ⟨g, hg⟩

theorem splitFun_rootPoint {α : q.pinning.rootIndex} (hα : α ∈ Ψ) (t : F) :
    splitFun sym S hinj (rootPoint q M α t) = rootLift sym S α t := by
  rw [splitFun_of_mem sym S hinj (rootPoint_mem q M hα t)]
  exact SplitK2CoverPushout.unipotentSplitting_rootPoint S _ hinj hα t

theorem splitFun_prod_ofFn {m : ℕ} (f : Fin m → q.pinning.rootIndex) (hf : ∀ r, f r ∈ Ψ)
    (a : Fin m → F) :
    splitFun sym S hinj (List.ofFn fun r => rootPoint q M (f r) (a r)).prod =
      (List.ofFn fun r => rootLift sym S (f r) (a r)).prod := by
  induction m with
  | zero => simpa using splitFun_one sym S hinj
  | succ m ih =>
    rw [List.ofFn_succ, List.prod_cons, List.ofFn_succ, List.prod_cons,
      splitFun_mul sym S hinj (rootPoint_mem q M (hf 0) _)
        (prod_ofFn_rootPoint_mem q M (fun r => f r.succ) (fun r => hf r.succ) _),
      splitFun_rootPoint sym S hinj (hf 0),
      ih (fun r => f r.succ) (fun r => hf r.succ) (fun r => a r.succ)]

end Split

/-- **Uniqueness on `U_Ψ(F)`.** Two maps `G(F) → Cover sym S` that are multiplicative on `U_Ψ(F)`
and have the same projection to `G(F)` there agree on `U_Ψ(F)`: they agree on each root
subgroup by the uniqueness of additive lifts (`eq_of_additive`). -/
theorem eqOn_rootSubgroupPoints {Ψ : Set q.pinning.rootIndex} {f g : rationalPoints G → Cover sym S}
    (hf : ∀ x ∈ rootSubgroupPoints q M Ψ, ∀ y ∈ rootSubgroupPoints q M Ψ, f (x * y) = f x * f y)
    (hg : ∀ x ∈ rootSubgroupPoints q M Ψ, ∀ y ∈ rootSubgroupPoints q M Ψ, g (x * y) = g x * g y)
    (hfg : ∀ x ∈ rootSubgroupPoints q M Ψ,
      (extension sym S).rightHom (f x) = (extension sym S).rightHom (g x)) :
    ∀ x ∈ rootSubgroupPoints q M Ψ, f x = g x := by
  have h1 : ∀ φ : rationalPoints G → Cover sym S,
      (∀ x ∈ rootSubgroupPoints q M Ψ, ∀ y ∈ rootSubgroupPoints q M Ψ, φ (x * y) = φ x * φ y) →
        φ 1 = 1 := fun φ hφ => by
    have e := hφ 1 (one_mem _) 1 (one_mem _)
    rw [mul_one] at e
    exact mul_eq_left.mp e.symm
  have hinv : ∀ φ : rationalPoints G → Cover sym S,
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
    have e := eq_of_additive sym S (f := fun t => f (rootPoint q M α t))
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
theorem conj_eq_of_mult {Ψ : Set q.pinning.rootIndex} {φ : rationalPoints G → Cover sym S}
    (hφ : ∀ x ∈ rootSubgroupPoints q M Ψ, ∀ y ∈ rootSubgroupPoints q M Ψ, φ (x * y) = φ x * φ y)
    (hπ : ∀ x ∈ rootSubgroupPoints q M Ψ, (extension sym S).rightHom (φ x) = x)
    (Y : Cover sym S) {y : rationalPoints G} (hYy : (extension sym S).rightHom Y = y)
    (hY : ∀ x ∈ rootSubgroupPoints q M Ψ, y * x * y⁻¹ ∈ rootSubgroupPoints q M Ψ)
    {x : rationalPoints G} (hx : x ∈ rootSubgroupPoints q M Ψ) :
    φ (y * x * y⁻¹) = Y * φ x * Y⁻¹ := by
  refine eqOn_rootSubgroupPoints sym S (f := fun x => φ (y * x * y⁻¹))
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
abbrev sPlus : rationalPoints G → Cover sym S := splitFun sym S (injOn_posRoots q M)

/-- The splitting over `U⁻(F)`, extended by `1`. -/
abbrev sMinus : rationalPoints G → Cover sym S := splitFun sym S (injOn_negRoots q M)

theorem sPlus_mul {g g' : rationalPoints G} (hg : g ∈ rootSubgroupPoints q M (posRoots q))
    (hg' : g' ∈ rootSubgroupPoints q M (posRoots q)) :
    sPlus sym S (g * g') = sPlus sym S g * sPlus sym S g' :=
  splitFun_mul sym S _ hg hg'

theorem sMinus_mul {g g' : rationalPoints G} (hg : g ∈ rootSubgroupPoints q M (negRoots q))
    (hg' : g' ∈ rootSubgroupPoints q M (negRoots q)) :
    sMinus sym S (g * g') = sMinus sym S g * sMinus sym S g' :=
  splitFun_mul sym S _ hg hg'

theorem sPlus_rootPoint {α : q.pinning.rootIndex} (hα : α ∈ posRoots q) (t : F) :
    sPlus sym S (rootPoint q M α t) = rootLift sym S α t :=
  splitFun_rootPoint sym S _ hα t

theorem sMinus_rootPoint {α : q.pinning.rootIndex} (hα : α ∈ negRoots q) (t : F) :
    sMinus sym S (rootPoint q M α t) = rootLift sym S α t :=
  splitFun_rootPoint sym S _ hα t

theorem rightHom_sPlus {g : rationalPoints G} (hg : g ∈ rootSubgroupPoints q M (posRoots q)) :
    (extension sym S).rightHom (sPlus sym S g) = g :=
  rightHom_splitFun sym S _ hg

theorem rightHom_sMinus {g : rationalPoints G} (hg : g ∈ rootSubgroupPoints q M (negRoots q)) :
    (extension sym S).rightHom (sMinus sym S g) = g :=
  rightHom_splitFun sym S _ hg

theorem sPlus_prod_ofFn {m : ℕ} (f : Fin m → q.pinning.rootIndex) (hf : ∀ r, f r ∈ posRoots q)
    (a : Fin m → F) :
    sPlus sym S (List.ofFn fun r => rootPoint q M (f r) (a r)).prod =
      (List.ofFn fun r => rootLift sym S (f r) (a r)).prod :=
  splitFun_prod_ofFn sym S _ f hf a

theorem sMinus_prod_ofFn {m : ℕ} (f : Fin m → q.pinning.rootIndex) (hf : ∀ r, f r ∈ negRoots q)
    (a : Fin m → F) :
    sMinus sym S (List.ofFn fun r => rootPoint q M (f r) (a r)).prod =
      (List.ofFn fun r => rootLift sym S (f r) (a r)).prod :=
  splitFun_prod_ofFn sym S _ f hf a

omit [TopologicalSpace F] in
/-- The big-cell map is injective. -/
theorem bigCellPoint_injective :
    Function.Injective (bigCellPoint q M (negOrder q) (posOrder q)) := by
  let : TopologicalSpace F := ⊥
  have : DiscreteTopology F := ⟨rfl⟩
  let := pointTopology G
  let := torusPointTopology p
  exact (isOpenEmbedding_bigCellPoint q M _ _).injective

open Classical in
/-- **The big-cell section** `σ : G(F) → Cover sym S`: on the big cell it sends
`v t u` (`v ∈ U⁻(F)`, `t ∈ T(F)`, `u ∈ U⁺(F)`) to `s⁻(v) · t̃ · s⁺(u)`, with `t̃` the image of
the distinguished section of the torus cover; outside the big cell it is `1`. -/
def sigma (g : rationalPoints G) : Cover sym S :=
  if hg : g ∈ bigCell (q := q) (M := M) then
    bigCellLift sym S (negOrder q) (posOrder q) hg.choose
  else 1

theorem sigma_bigCellPoint
    (x : (Fin (negList q).length → F) × rationalPoints p.torus.toGrp ×
      (Fin (posList q).length → F)) :
    sigma sym S (bigCellPoint q M (negOrder q) (posOrder q) x) =
      bigCellLift sym S (negOrder q) (posOrder q) x := by
  have hg : bigCellPoint q M (negOrder q) (posOrder q) x ∈ bigCell (q := q) (M := M) := ⟨x, rfl⟩
  rw [sigma, dite_eq_left hg, bigCellPoint_injective hg.choose_spec]

theorem bigCellLift_eq
    (x : (Fin (negList q).length → F) × rationalPoints p.torus.toGrp ×
      (Fin (posList q).length → F)) :
    bigCellLift sym S (negOrder q) (posOrder q) x =
      sMinus sym S (List.ofFn fun r => rootPoint q M (negOrder q r) (x.1 r)).prod *
        sectionLift sym S x.2.1 *
        sPlus sym S (List.ofFn fun r => rootPoint q M (posOrder q r) (x.2.2 r)).prod := by
  rw [sMinus_prod_ofFn sym S _ (fun r => (negOrder q r).2),
    sPlus_prod_ofFn sym S _ (fun r => (posOrder q r).2)]
  rfl

/-- **The section on the big cell.** For `v ∈ U⁻(F)`, `t ∈ T(F)` and `u ∈ U⁺(F)` the product
`v t u` lies in the big cell and `σ(v t u) = s⁻(v) · t̃ · s⁺(u)`. -/
theorem sigma_cell {V U : rationalPoints G} (hV : V ∈ rootSubgroupPoints q M (negRoots q))
    (t : rationalPoints p.torus.toGrp) (hU : U ∈ rootSubgroupPoints q M (posRoots q)) :
    V * torusMap (p.derivedCoverChoice d π h) t * U ∈ bigCell (q := q) (M := M) ∧
      sigma sym S (V * torusMap (p.derivedCoverChoice d π h) t * U) =
        sMinus sym S V * sectionLift sym S t * sPlus sym S U := by
  obtain ⟨a, rfl⟩ := exists_eq_prod_negOrder q M hV
  obtain ⟨b, rfl⟩ := exists_eq_prod_posOrder q M hU
  have e : bigCellPoint q M (negOrder q) (posOrder q) (a, t, b) =
      (List.ofFn fun r => rootPoint q M (negOrder q r) (a r)).prod *
        torusMap (p.derivedCoverChoice d π h) t *
        (List.ofFn fun r => rootPoint q M (posOrder q r) (b r)).prod := rfl
  refine ⟨⟨(a, t, b), e⟩, ?_⟩
  rw [← e, sigma_bigCellPoint, bigCellLift_eq]

/-- On the big cell, `σ` lies over the identity. -/
theorem rightHom_sigma {g : rationalPoints G} (hg : g ∈ bigCell (q := q) (M := M)) :
    (extension sym S).rightHom (sigma sym S g) = g := by
  obtain ⟨V, hV, t, U, hU, rfl⟩ := LocalSplitCover.exists_of_mem_bigCell hg
  rw [(sigma_cell sym S hV t hU).2, map_mul, map_mul, rightHom_sMinus sym S hV,
    rightHom_sPlus sym S hU, rightHom_sectionLift]

/-- **Left `U⁻(F)`-equivariance.** -/
theorem sigma_mul_left {v g : rationalPoints G} (hv : v ∈ rootSubgroupPoints q M (negRoots q))
    (hg : g ∈ bigCell (q := q) (M := M)) :
    v * g ∈ bigCell (q := q) (M := M) ∧ sigma sym S (v * g) = sMinus sym S v * sigma sym S g := by
  obtain ⟨V, hV, t, U, hU, rfl⟩ := LocalSplitCover.exists_of_mem_bigCell hg
  have e : v * (V * torusMap (p.derivedCoverChoice d π h) t * U) =
      (v * V) * torusMap (p.derivedCoverChoice d π h) t * U := by group
  rw [e, (sigma_cell sym S hV t hU).2]
  refine ⟨(sigma_cell sym S (mul_mem hv hV) t hU).1, ?_⟩
  rw [(sigma_cell sym S (mul_mem hv hV) t hU).2, sMinus_mul sym S hv hV]
  group

/-- **Right `U⁺(F)`-equivariance.** -/
theorem sigma_mul_right {g u : rationalPoints G} (hg : g ∈ bigCell (q := q) (M := M))
    (hu : u ∈ rootSubgroupPoints q M (posRoots q)) :
    g * u ∈ bigCell (q := q) (M := M) ∧ sigma sym S (g * u) = sigma sym S g * sPlus sym S u := by
  obtain ⟨V, hV, t, U, hU, rfl⟩ := LocalSplitCover.exists_of_mem_bigCell hg
  have e : V * torusMap (p.derivedCoverChoice d π h) t * U * u =
      V * torusMap (p.derivedCoverChoice d π h) t * (U * u) := by group
  rw [e, (sigma_cell sym S hV t hU).2]
  refine ⟨(sigma_cell sym S hV t (mul_mem hU hu)).1, ?_⟩
  rw [(sigma_cell sym S hV t (mul_mem hU hu)).2, sPlus_mul sym S hU hu]
  group

/-- The splitting over `U⁻(F)` is compatible with conjugation by the image of any element of the
cover over a point of `T(F)`. -/
theorem sMinus_torus_conj (Y : Cover sym S) (t : rationalPoints p.torus.toGrp)
    (hY : (extension sym S).rightHom Y = torusMap (p.derivedCoverChoice d π h) t)
    {v : rationalPoints G} (hv : v ∈ rootSubgroupPoints q M (negRoots q)) :
    sMinus sym S (torusMap (p.derivedCoverChoice d π h) t * v *
      (torusMap (p.derivedCoverChoice d π h) t)⁻¹) = Y * sMinus sym S v * Y⁻¹ :=
  conj_eq_of_mult sym S (fun _ ha _ hb => sMinus_mul sym S ha hb)
    (fun _ ha => rightHom_splitFun sym S _ ha) Y hY
    (fun _ ha => torusMap_conj_mem sym S _ t ha) hv

/-- The splitting over `U⁺(F)` is compatible with conjugation by the image of any element of the
cover over a point of `T(F)`. -/
theorem sPlus_torus_conj (Y : Cover sym S) (t : rationalPoints p.torus.toGrp)
    (hY : (extension sym S).rightHom Y = torusMap (p.derivedCoverChoice d π h) t)
    {u : rationalPoints G} (hu : u ∈ rootSubgroupPoints q M (posRoots q)) :
    sPlus sym S (torusMap (p.derivedCoverChoice d π h) t * u *
      (torusMap (p.derivedCoverChoice d π h) t)⁻¹) = Y * sPlus sym S u * Y⁻¹ :=
  conj_eq_of_mult sym S (fun _ ha _ hb => sPlus_mul sym S ha hb)
    (fun _ ha => rightHom_splitFun sym S _ ha) Y hY
    (fun _ ha => torusMap_conj_mem sym S _ t ha) hu

/-- **Left equivariance under `n`-th powers of `T(F)`.** -/
theorem sigma_torus_mul {t₀ : rationalPoints p.torus.toGrp}
    (ht₀ : t₀ ∈ TorusSymbol.powerSubgroup p.torus n) {g : rationalPoints G}
    (hg : g ∈ bigCell (q := q) (M := M)) :
    torusMap (p.derivedCoverChoice d π h) t₀ * g ∈ bigCell (q := q) (M := M) ∧
      sigma sym S (torusMap (p.derivedCoverChoice d π h) t₀ * g) =
        sectionLift sym S t₀ * sigma sym S g := by
  obtain ⟨V, hV, t, U, hU, rfl⟩ := LocalSplitCover.exists_of_mem_bigCell hg
  set T₀ := torusMap (p.derivedCoverChoice d π h) t₀
  have hV' : T₀ * V * T₀⁻¹ ∈ rootSubgroupPoints q M (negRoots q) :=
    torusMap_conj_mem sym S _ t₀ hV
  have e : T₀ * (V * torusMap (p.derivedCoverChoice d π h) t * U) =
      (T₀ * V * T₀⁻¹) * torusMap (p.derivedCoverChoice d π h) (t₀ * t) * U := by
    rw [show torusMap (p.derivedCoverChoice d π h) (t₀ * t) =
      T₀ * torusMap (p.derivedCoverChoice d π h) t from map_mul _ t₀ t]
    group
  rw [e, (sigma_cell sym S hV t hU).2]
  refine ⟨(sigma_cell sym S hV' _ hU).1, ?_⟩
  rw [(sigma_cell sym S hV' _ hU).2, sMinus_torus_conj sym S (sectionLift sym S t₀) t₀
    (rightHom_sectionLift sym S t₀) hV, sectionLift_mul_of_mem_left sym S ht₀]
  group

/-! ### The rank-one exchange on the big cell -/

/-- **Left multiplication by `x_i(c)`.** Let `i` be a simple root, `v ∈ U⁻(F)` with
`v · x_{-i}(-b) ∈ U_{Φ⁻ ∖ {-i}}(F)` (so `b` is the `-i`-coordinate of `v`), and `c ∈ F` with
`1 + bc` an `n`-th power. Then `x_i(c) v t u` lies in the big cell and
`σ(x_i(c) v t u) = x̃_i(c) σ(v t u)`. -/
theorem sigma_rootLift_mul (i : q.pinning.base.support) {V U : rationalPoints G}
    (hV : V ∈ rootSubgroupPoints q M (negRoots q)) (t : rationalPoints p.torus.toGrp)
    (hU : U ∈ rootSubgroupPoints q M (posRoots q)) {b c : F}
    (hb : V * rootPoint q M (negIndex q.pinning.rootDatum i) (-b) ∈
      rootSubgroupPoints q M (negMinus q i))
    (z : Fˣ) (hz : 1 + b * c = ((z ^ n : Fˣ) : F)) :
    rootPoint q M i c * (V * torusMap (p.derivedCoverChoice d π h) t * U) ∈
        bigCell (q := q) (M := M) ∧
      sigma sym S (rootPoint q M i c * (V * torusMap (p.derivedCoverChoice d π h) t * U)) =
        rootLift sym S i c * sigma sym S (V * torusMap (p.derivedCoverChoice d π h) t * U) := by
  set T := torusMap (p.derivedCoverChoice d π h)
  set ni : q.pinning.rootIndex := negIndex q.pinning.rootDatum i
  set τ := TorusSymbol.cocharacterPoint (p.rootDatum.coroot (q.simpleEquiv i : p.rootIndex))
    (z ^ n)
  set w := 1 + b * c
  set V' := V * rootPoint q M ni (-b)
  have hni : ni ∈ negRoots q := LocalSplitCover.negIndex_mem_negRoots q i
  have hi : (i : q.pinning.rootIndex) ∈ posRoots q := LocalSplitCover.simple_mem_posRoots q i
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
    torusMap_inv_conj_mem sym S _ t (rootPoint_mem q M hi _)
  have hL : rootPoint q M i c * V' * (rootPoint q M i c)⁻¹ * rootPoint q M ni (b / w) ∈
      rootSubgroupPoints q M (negRoots q) :=
    mul_mem (hmono hV'') (rootPoint_mem q M hni _)
  have hR : (T t)⁻¹ * rootPoint q M i (c / w) * ((T t)⁻¹)⁻¹ * U ∈
      rootSubgroupPoints q M (posRoots q) :=
    mul_mem hX hU
  have hrank : rootPoint q M i c * rootPoint q M ni b =
      rootPoint q M ni (b / w) * T τ * rootPoint q M i (c / w) :=
    rootPoint_mul_opposite sym S i z hz
  have key : rootPoint q M i c * (V * T t * U) =
      (rootPoint q M i c * V' * (rootPoint q M i c)⁻¹ * rootPoint q M ni (b / w)) * T (τ * t) *
        ((T t)⁻¹ * rootPoint q M i (c / w) * ((T t)⁻¹)⁻¹ * U) := by
    rw [show T (τ * t) = T τ * T t from map_mul _ τ t]
    calc rootPoint q M i c * (V * T t * U)
        = rootPoint q M i c * V' * (rootPoint q M i c)⁻¹ *
            (rootPoint q M i c * rootPoint q M ni b) * T t * U := by rw [hVV]; group
      _ = _ := by rw [hrank]; group
  rw [key]
  refine ⟨(sigma_cell sym S hL _ hR).1, ?_⟩
  rw [(sigma_cell sym S hL _ hR).2, (sigma_cell sym S hV t hU).2,
    sMinus_mul sym S (hmono hV'') (rootPoint_mem q M hni _),
    sPlus_mul sym S hX hU, sectionLift_mul_of_mem_left sym S hτ,
    sMinus_rootPoint sym S hni]
  have h1 : sMinus sym S (rootPoint q M i c * V' * (rootPoint q M i c)⁻¹) =
      rootLift sym S i c * sMinus sym S V' * (rootLift sym S i c)⁻¹ :=
    conj_eq_of_mult sym S (Ψ := negMinus q i)
      (fun _ ha _ hb => sMinus_mul sym S (hmono ha) (hmono hb))
      (fun _ ha => rightHom_splitFun sym S _ (hmono ha)) _ (rightHom_rootLift sym S _ _)
      (fun _ ha => rootPoint_simple_conj_mem_negMinus M i c ha) hb
  have h2 : sPlus sym S ((T t)⁻¹ * rootPoint q M i (c / w) * ((T t)⁻¹)⁻¹) =
      (sectionLift sym S t)⁻¹ * rootLift sym S i (c / w) * ((sectionLift sym S t)⁻¹)⁻¹ := by
    rw [conj_eq_of_mult sym S (Ψ := posRoots q)
      (fun _ ha _ hb => sPlus_mul sym S ha hb)
      (fun _ ha => rightHom_splitFun sym S _ ha) (sectionLift sym S t)⁻¹ (y := (T t)⁻¹)
      (by rw [map_inv, rightHom_sectionLift])
      (fun _ ha => torusMap_inv_conj_mem sym S _ t ha)
      (rootPoint_mem q M hi _), sPlus_rootPoint sym S hi]
  have h3 : sMinus sym S V = sMinus sym S V' * rootLift sym S ni b := by
    rw [hVV, sMinus_mul sym S (hmono hb) (rootPoint_mem q M hni _),
      sMinus_rootPoint sym S hni]
  have hrank' : rootLift sym S i c * rootLift sym S ni b =
      rootLift sym S ni (b / w) * sectionLift sym S τ * rootLift sym S i (c / w) :=
    rootLift_mul_opposite sym S i z hz
  rw [h1, h2, h3]
  calc rootLift sym S i c * sMinus sym S V' * (rootLift sym S i c)⁻¹ * rootLift sym S ni (b / w) *
        (sectionLift sym S τ * sectionLift sym S t) *
        ((sectionLift sym S t)⁻¹ * rootLift sym S i (c / w) * ((sectionLift sym S t)⁻¹)⁻¹ *
          sPlus sym S U)
      = rootLift sym S i c * sMinus sym S V' * (rootLift sym S i c)⁻¹ *
          (rootLift sym S ni (b / w) * sectionLift sym S τ * rootLift sym S i (c / w)) *
          sectionLift sym S t * sPlus sym S U := by group
    _ = rootLift sym S i c * sMinus sym S V' * (rootLift sym S i c)⁻¹ *
          (rootLift sym S i c * rootLift sym S ni b) * sectionLift sym S t * sPlus sym S U := by
        rw [hrank']
    _ = _ := by group

/-- **Right multiplication by `x_{-i}(e)`.** Let `i` be a simple root, `u ∈ U⁺(F)` with
`x_i(-a) · u ∈ U_{Φ⁺ ∖ {i}}(F)` (so `a` is the `i`-coordinate of `u`), and `e ∈ F` with
`1 + ea` an `n`-th power. Then `v t u x_{-i}(e)` lies in the big cell and
`σ(v t u x_{-i}(e)) = σ(v t u) x̃_{-i}(e)`. -/
theorem sigma_mul_rootLift (i : q.pinning.base.support) {V U : rationalPoints G}
    (hV : V ∈ rootSubgroupPoints q M (negRoots q)) (t : rationalPoints p.torus.toGrp)
    (hU : U ∈ rootSubgroupPoints q M (posRoots q)) {a e : F}
    (ha : rootPoint q M i (-a) * U ∈ rootSubgroupPoints q M (posMinus q i))
    (z : Fˣ) (hz : 1 + e * a = ((z ^ n : Fˣ) : F)) :
    V * torusMap (p.derivedCoverChoice d π h) t * U *
        rootPoint q M (negIndex q.pinning.rootDatum i) e ∈ bigCell (q := q) (M := M) ∧
      sigma sym S (V * torusMap (p.derivedCoverChoice d π h) t * U *
          rootPoint q M (negIndex q.pinning.rootDatum i) e) =
        sigma sym S (V * torusMap (p.derivedCoverChoice d π h) t * U) *
          rootLift sym S (negIndex q.pinning.rootDatum i) e := by
  set T := torusMap (p.derivedCoverChoice d π h)
  set ni : q.pinning.rootIndex := negIndex q.pinning.rootDatum i
  set τ := TorusSymbol.cocharacterPoint (p.rootDatum.coroot (q.simpleEquiv i : p.rootIndex))
    (z ^ n)
  set w := 1 + e * a
  set U' := rootPoint q M i (-a) * U
  have hni : ni ∈ negRoots q := LocalSplitCover.negIndex_mem_negRoots q i
  have hi : (i : q.pinning.rootIndex) ∈ posRoots q := LocalSplitCover.simple_mem_posRoots q i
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
    torusMap_conj_mem sym S _ _ (rootPoint_mem q M hni _)
  have hL : V * (T t * rootPoint q M ni (e / w) * (T t)⁻¹) ∈
      rootSubgroupPoints q M (negRoots q) :=
    mul_mem hV hX
  have hR : rootPoint q M i (a / w) *
      (rootPoint q M ni (-e) * U' * (rootPoint q M ni (-e))⁻¹) ∈
      rootSubgroupPoints q M (posRoots q) :=
    mul_mem (rootPoint_mem q M hi _) (hmono hU'')
  have hrank : rootPoint q M i a * rootPoint q M ni e =
      rootPoint q M ni (e / w) * T τ * rootPoint q M i (a / w) :=
    rootPoint_mul_opposite sym S i (b := e) (c := a) z hz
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
  refine ⟨(sigma_cell sym S hL _ hR).1, ?_⟩
  rw [(sigma_cell sym S hL _ hR).2, (sigma_cell sym S hV t hU).2,
    sMinus_mul sym S hV hX, sPlus_mul sym S (rootPoint_mem q M hi _) (hmono hU''),
    sectionLift_mul_of_mem_right sym S _ hτ, sPlus_rootPoint sym S hi,
    sMinus_torus_conj sym S (sectionLift sym S t) t (rightHom_sectionLift sym S t)
      (rootPoint_mem q M hni _), sMinus_rootPoint sym S hni]
  have h1 : sPlus sym S (rootPoint q M ni (-e) * U' * (rootPoint q M ni (-e))⁻¹) =
      rootLift sym S ni (-e) * sPlus sym S U' * (rootLift sym S ni (-e))⁻¹ :=
    conj_eq_of_mult sym S (Ψ := posMinus q i)
      (fun _ ha _ hb => sPlus_mul sym S (hmono ha) (hmono hb))
      (fun _ ha => rightHom_splitFun sym S _ (hmono ha)) _ (rightHom_rootLift sym S _ _)
      (fun _ ha => rootPoint_negSimple_conj_mem_posMinus M i (-e) ha) ha
  have h3 : sPlus sym S U = rootLift sym S i a * sPlus sym S U' := by
    rw [hUU, sPlus_mul sym S (rootPoint_mem q M hi _) (hmono ha), sPlus_rootPoint sym S hi]
  have hrank' : rootLift sym S i a * rootLift sym S ni e =
      rootLift sym S ni (e / w) * sectionLift sym S τ * rootLift sym S i (a / w) :=
    rootLift_mul_opposite sym S i (b := e) (c := a) z hz
  rw [h1, h3, rootLift_neg]
  calc sMinus sym S V * (sectionLift sym S t * rootLift sym S ni (e / w) * (sectionLift sym S t)⁻¹) *
        (sectionLift sym S t * sectionLift sym S τ) *
        (rootLift sym S i (a / w) *
          ((rootLift sym S ni e)⁻¹ * sPlus sym S U' * ((rootLift sym S ni e)⁻¹)⁻¹))
      = sMinus sym S V * sectionLift sym S t *
          (rootLift sym S ni (e / w) * sectionLift sym S τ * rootLift sym S i (a / w)) *
          ((rootLift sym S ni e)⁻¹ * sPlus sym S U' * ((rootLift sym S ni e)⁻¹)⁻¹) := by group
    _ = sMinus sym S V * sectionLift sym S t * (rootLift sym S i a * rootLift sym S ni e) *
          ((rootLift sym S ni e)⁻¹ * sPlus sym S U' * ((rootLift sym S ni e)⁻¹)⁻¹) := by
        rw [hrank']
    _ = _ := by group

end Langlands.Covering.BrylinskiDeligne.SymbolSplitCover
