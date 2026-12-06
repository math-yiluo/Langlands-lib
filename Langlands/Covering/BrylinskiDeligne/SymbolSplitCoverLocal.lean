import Langlands.Covering.BrylinskiDeligne.SymbolSplitCoverSigma
import Langlands.Covering.BrylinskiDeligne.LocalSplitCoverLocal

/-! # Local multiplicativity of the big-cell section for a symbol of bounded exponent

Let `σ = sigma sym S : G(F) → Cover sym S` be the big-cell section of
`Langlands.Covering.BrylinskiDeligne.SymbolSplitCoverSigma`, for a symbol
`sym : ExponentSymbol F A n` over a topological field `F` with open units, `G(F)` and `T(F)` with
the topologies of rational points. This module proves that `σ` is multiplicative near `(1, 1)`
(`eventually_sigma_mul`) and that conjugation by every element of the cover is compatible with
`σ` near `1` (`isGood`).

* `isTopologicalGroup_points`, `isTopologicalGroup_torusPoints`, `eventually_eq_pow`: `G(F)` and
  `T(F)` are topological groups, and a function tending to `1` takes values in the `n`-th powers
  of `Fˣ` eventually, since these form an open subset.
* `isOpenEmbedding_cellPoint`, `bigCell_mem_nhds`, `continuous_rootPoint`,
  `continuous_torusMap`: the big-cell map in height order is an open embedding, the big cell is a
  neighbourhood of `1`, and root points and the torus map are continuous.
* `sigma_rootPoint`, `sigma_torusMap`, `sigma_one`: exact values of `σ`.
* `IsGood`, `goodSubgroup`, `isGood`: an element `x` is good when
  `σ(x̄ g x̄⁻¹) = x σ(g) x⁻¹` for `g` near `1`; the good elements form a subgroup that contains
  the root lifts and the image of the torus cover, hence everything.
* `IsLeftCompatible`, `isLeftCompatible`, `eventually_sigma_prod_mul`: `σ(x_α(c) g) = x̃_α(c) σ(g)`
  for `(c, g)` near `(0, 1)`, for every root `α`, and for ordered products of root points.
* `eventually_sigma_mul`: `σ(g h) = σ(g) σ(h)` for `(g, h)` near `(1, 1)`.

The cell coordinates (`cellPoint`, `cellOrigin`, `negSimpleCoord`, `posSimpleCoord`) and the
section lemma `eventually_eq_section` are in
`Langlands.Covering.BrylinskiDeligne.LocalSplitCoverLocal`.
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

/-! ### Topological preliminaries -/

section Basic

variable {F : Type u} [Field F] [TopologicalSpace F] [IsTopologicalRing F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]

/-- `G(F)` is a topological group. -/
theorem isTopologicalGroup_points (P : SplitPinning G) :
    @IsTopologicalGroup (rationalPoints G) (pointTopology G) _ := by
  have : Smooth G.X.hom := P.isConnectedReductive.smooth
  have : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
  exact Langlands.AlgebraicGeometry.PointTopology.rationalPoint_isTopologicalGroup F G

/-- `T(F)` is a topological group. -/
theorem isTopologicalGroup_torusPoints (P : SplitPinning G) :
    @IsTopologicalGroup (rationalPoints P.torus.toGrp) (torusPointTopology P) _ := by
  have : Smooth P.torus.toGrp.X.hom := P.isSplitTorus.smooth
  have : IsAffine P.torus.toGrp.X.left := TorusSymbol.isAffine_left P.isSplitTorus
  exact Langlands.AlgebraicGeometry.PointTopology.rationalPoint_isTopologicalGroup F P.torus.toGrp

omit [IsTopologicalRing F] in
/-- Values near `1` of a function tending to `1` are `n`-th powers of units, when the `n`-th
powers form an open subset of `F^×` and the units of `F` form an open subspace. -/
theorem eventually_eq_pow [IsOpenUnits F] {n : ℕ}
    (hn : IsOpen ((powMonoidHom n : Fˣ →* Fˣ).range : Set Fˣ)) {X : Type*} {l : Filter X}
    {f : X → F} (hf : Tendsto f l (𝓝 1)) : ∀ᶠ x in l, ∃ z : Fˣ, f x = ((z ^ n : Fˣ) : F) := by
  let N : Set F := Units.val '' ((powMonoidHom n : Fˣ →* Fˣ).range : Set Fˣ)
  have hN : IsOpen N := IsOpenUnits.isOpenEmbedding_unitsVal.isOpenMap _ hn
  have h1 : (1 : F) ∈ N := ⟨1, one_mem _, Units.val_one⟩
  filter_upwards [hf.eventually (hN.mem_nhds h1)] with x hx
  obtain ⟨u, ⟨z, hz⟩, hu⟩ := hx
  exact ⟨z, by rw [← hu, ← hz]; rfl⟩

end Basic

variable {F : Type u} [Field F] [TopologicalSpace F] [IsTopologicalRing F] [IsOpenUnits F]
  {A : Type w} [CommGroup A] {n : ℕ} (sym : ExponentSymbol F A n)
  {G D C : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom] [IsAffineHom C.X.hom]
  {p : SplitPinning G} {d : D ⟶ G} {π : C ⟶ D} {h : IsSimplyConnectedDerivedCover d π}
  {q : p.DerivedCoverPinning d π h} {CD : ChevalleyLieData q.pinning.rootDatum q.pinning.base}
  {M : CD.toChevalleyData.ChevGroup F} {Q : WeylInvariantQuadraticForm p}
  {δ : BisectorDatum p Q} {E : Type v} [Group E] (S : SteinbergTorusCover q M δ E)

/-- The topology of `G(F)`. -/
local instance instPointTopology : TopologicalSpace (rationalPoints G) := pointTopology G

/-- The topology of `T(F)`. -/
local instance instTorusPointTopology : TopologicalSpace (rationalPoints p.torus.toGrp) :=
  torusPointTopology p

/-! ### Coordinates on the big cell -/

section Cell

variable (q M)

/-- The big-cell map in height order is an open embedding. -/
theorem isOpenEmbedding_cellPoint : IsOpenEmbedding (cellPoint q M) := by
  exact isOpenEmbedding_bigCellPoint q M _ _

/-- The big-cell map carries the neighbourhoods of the origin onto those of `1`. -/
theorem map_cellPoint_nhds : map (cellPoint q M) (𝓝 (cellOrigin q)) = 𝓝 1 := by
  rw [(isOpenEmbedding_cellPoint q M).map_nhds_eq, cellPoint_origin]

/-- `map_cellPoint_nhds` with an extra factor on the right. -/
theorem map_prodMap_cellPoint_left {X : Type*} [TopologicalSpace X] (x₀ : X) :
    map (Prod.map (cellPoint q M) id) (𝓝 (cellOrigin q, x₀)) = 𝓝 ((1 : rationalPoints G), x₀) := by
  rw [show 𝓝 (cellOrigin q, x₀) = 𝓝 (cellOrigin q) ×ˢ 𝓝 x₀ from nhds_prod_eq,
    show 𝓝 ((1 : rationalPoints G), x₀) = 𝓝 (1 : rationalPoints G) ×ˢ 𝓝 x₀ from nhds_prod_eq,
    ← Filter.prod_map_map_eq', map_cellPoint_nhds q M, Filter.map_id]

/-- `map_cellPoint_nhds` with an extra factor on the left. -/
theorem map_prodMap_cellPoint_right {X : Type*} [TopologicalSpace X] (x₀ : X) :
    map (Prod.map id (cellPoint q M)) (𝓝 (x₀, cellOrigin q)) = 𝓝 (x₀, (1 : rationalPoints G)) := by
  rw [show 𝓝 (x₀, cellOrigin q) = 𝓝 x₀ ×ˢ 𝓝 (cellOrigin q) from nhds_prod_eq,
    show 𝓝 (x₀, (1 : rationalPoints G)) = 𝓝 x₀ ×ˢ 𝓝 (1 : rationalPoints G) from nhds_prod_eq,
    ← Filter.prod_map_map_eq', map_cellPoint_nhds q M, Filter.map_id]

/-- The big cell is a neighbourhood of `1`. -/
theorem bigCell_mem_nhds : bigCell (q := q) (M := M) ∈ 𝓝 (1 : rationalPoints G) :=
  (isOpenEmbedding_cellPoint q M).isOpen_range.mem_nhds ⟨cellOrigin q, cellPoint_origin q M⟩

/-- Root points are continuous: they are restrictions of the big-cell map. -/
theorem continuous_rootPoint (α : q.pinning.rootIndex) : Continuous (rootPoint q M α) := by
  have hc := (isOpenEmbedding_cellPoint q M).continuous
  by_cases hα : q.pinning.base.IsPos α
  · obtain ⟨r, hr⟩ := (posOrder q).surjective ⟨α, hα⟩
    have e : rootPoint q M α = fun s => cellPoint q M (0, 1, Pi.single r s) := by
      funext s
      rw [cellPoint_single_pos, hr]
    rw [e]
    exact hc.comp (continuous_const.prodMk (continuous_const.prodMk (continuous_single (A := fun _ => F) r)))
  · obtain ⟨r, hr⟩ := (negOrder q).surjective ⟨α, hα⟩
    have e : rootPoint q M α = fun s => cellPoint q M (Pi.single r s, 1, 0) := by
      funext s
      rw [cellPoint_single_neg, hr]
    rw [e]
    exact hc.comp ((continuous_single (A := fun _ => F) r).prodMk continuous_const)

include q M in
/-- The map `T(F) → G(F)` is continuous: it is a restriction of the big-cell map. -/
theorem continuous_torusMap :
    Continuous fun t : rationalPoints p.torus.toGrp => torusMap (p.derivedCoverChoice d π h) t := by
  have e : (fun t : rationalPoints p.torus.toGrp => torusMap (p.derivedCoverChoice d π h) t) =
      fun t => cellPoint q M (0, t, 0) := funext fun t => (cellPoint_torus q M t).symm
  rw [e]
  exact (isOpenEmbedding_cellPoint q M).continuous.comp
    (continuous_const.prodMk (continuous_id.prodMk continuous_const))

omit [IsOpenUnits F] in
/-- The `x_{-i}`-coordinate on the big cell is continuous. -/
theorem continuous_negSimpleCoord (i : q.pinning.base.support) :
    Continuous (negSimpleCoord q i) := by
  classical
  unfold negSimpleCoord
  refine continuous_finsetSum _ fun r _ => ?_
  by_cases hr : (negOrder q r : q.pinning.rootIndex) = negIndex q.pinning.rootDatum i
  · simp only [hr, ite_true]
    exact (continuous_apply r).comp continuous_fst
  · simp only [hr, ite_false]
    exact continuous_const

omit [IsOpenUnits F] in
/-- The `x_i`-coordinate on the big cell is continuous. -/
theorem continuous_posSimpleCoord (i : q.pinning.base.support) :
    Continuous (posSimpleCoord q i) := by
  classical
  unfold posSimpleCoord
  refine continuous_finsetSum _ fun r _ => ?_
  by_cases hr : (posOrder q r : q.pinning.rootIndex) = i
  · simp only [hr, ite_true]
    exact (continuous_apply r).comp (continuous_snd.comp continuous_snd)
  · simp only [hr, ite_false]
    exact continuous_const

end Cell

/-! ### Exact values of the section -/

omit [IsTopologicalRing F] [IsOpenUnits F] in
theorem sMinus_one : sMinus sym S (q := q) (M := M) 1 = 1 :=
  splitFun_one sym S _

omit [IsTopologicalRing F] [IsOpenUnits F] in
theorem sPlus_one : sPlus sym S (q := q) (M := M) 1 = 1 :=
  splitFun_one sym S _

omit [IsTopologicalRing F] [IsOpenUnits F] in
theorem sectionLift_one : sectionLift sym S (1 : rationalPoints p.torus.toGrp) = 1 := by
  rw [sectionLift, SymbolTorusCover.sectionMap_one, map_one]

omit [IsTopologicalRing F] [IsOpenUnits F] in
/-- On a root subgroup the section is the root lift. -/
theorem sigma_rootPoint (α : q.pinning.rootIndex) (s : F) :
    sigma sym S (rootPoint q M α s) = rootLift sym S α s := by
  by_cases hα : q.pinning.base.IsPos α
  · have e : rootPoint q M α s =
        1 * torusMap (p.derivedCoverChoice d π h) (1 : rationalPoints p.torus.toGrp) *
          rootPoint q M α s := by
      rw [torusMap_one, one_mul, one_mul]
    rw [e, (sigma_cell sym S (one_mem _) 1 (rootPoint_mem q M hα s)).2, sMinus_one,
      sectionLift_one, sPlus_rootPoint sym S hα, one_mul, one_mul]
  · have e : rootPoint q M α s =
        rootPoint q M α s *
          torusMap (p.derivedCoverChoice d π h) (1 : rationalPoints p.torus.toGrp) * 1 := by
      rw [torusMap_one, mul_one, mul_one]
    rw [e, (sigma_cell sym S (rootPoint_mem q M hα s) 1 (one_mem _)).2, sPlus_one,
      sectionLift_one, sMinus_rootPoint sym S hα, mul_one, mul_one]

omit [IsTopologicalRing F] [IsOpenUnits F] in
/-- On the torus the section is the distinguished section. -/
theorem sigma_torusMap (t : rationalPoints p.torus.toGrp) :
    sigma sym S (torusMap (p.derivedCoverChoice d π h) t) = sectionLift sym S t := by
  have e : torusMap (p.derivedCoverChoice d π h) t =
      1 * torusMap (p.derivedCoverChoice d π h) t * 1 := by
    rw [one_mul, mul_one]
  rw [e, (sigma_cell sym S (q := q) (M := M) (one_mem _) t (one_mem _)).2, sMinus_one, sPlus_one,
    one_mul, mul_one]

omit [IsTopologicalRing F] [IsOpenUnits F] in
/-- `σ(1) = 1`. -/
theorem sigma_one : sigma sym S (q := q) (M := M) 1 = 1 := by
  have e := sigma_torusMap sym S (q := q) (M := M) 1
  rwa [torusMap_one, sectionLift_one] at e

/-! ### Good elements -/

/-- An element `x` of the cover is *good* when, near `1`, conjugation by `x` and by its image in
`G(F)` are compatible with the section `σ`. -/
def IsGood (x : Cover sym S) : Prop :=
  ∀ᶠ g in 𝓝 (1 : rationalPoints G),
    sigma sym S ((extension sym S).rightHom x * g * ((extension sym S).rightHom x)⁻¹) =
      x * sigma sym S g * x⁻¹

omit [IsOpenUnits F] in
/-- Conjugation by a fixed element of `G(F)` tends to `1` at `1`. -/
theorem tendsto_conj_one (P : SplitPinning G) (a : rationalPoints G) :
    Tendsto (fun g => a * g * a⁻¹) (𝓝 (1 : rationalPoints G)) (𝓝 1) := by
  have := isTopologicalGroup_points P
  exact ((continuous_const.mul continuous_id).mul continuous_const).tendsto' 1 1
    (by show a * 1 * a⁻¹ = 1; rw [mul_one, mul_inv_cancel])

/-- The good elements form a subgroup. -/
def goodSubgroup : Subgroup (Cover sym S) where
  carrier := {x | IsGood sym S x}
  one_mem' := Filter.Eventually.of_forall fun g => by
    simp only [map_one, one_mul, inv_one, mul_one]
  mul_mem' := by
    intro x y hx hy
    have ht := tendsto_conj_one p ((extension sym S).rightHom y)
    change IsGood sym S (x * y)
    filter_upwards [hy, ht.eventually hx] with g h1 h2
    rw [map_mul, show (extension sym S).rightHom x * (extension sym S).rightHom y * g *
        ((extension sym S).rightHom x * (extension sym S).rightHom y)⁻¹ =
      (extension sym S).rightHom x * ((extension sym S).rightHom y * g *
        ((extension sym S).rightHom y)⁻¹) * ((extension sym S).rightHom x)⁻¹ by group, h2, h1]
    group
  inv_mem' := by
    intro x hx
    have ht := tendsto_conj_one p ((extension sym S).rightHom x)⁻¹
    change IsGood sym S x⁻¹
    filter_upwards [ht.eventually hx] with g h1
    rw [show (extension sym S).rightHom x * (((extension sym S).rightHom x)⁻¹ * g *
        ((extension sym S).rightHom x)⁻¹⁻¹) * ((extension sym S).rightHom x)⁻¹ = g by group]
      at h1
    rw [map_inv, h1]
    group

omit [IsOpenUnits F] in
/-- Goodness is membership in `goodSubgroup`. -/
theorem isGood_iff (x : Cover sym S) : IsGood sym S x ↔ x ∈ goodSubgroup sym S :=
  Iff.rfl

/-- `x̃_i(c)` is good for a simple root `i`: conjugation by `x_i(c)` is the left rank-one exchange
followed by the exact right `U⁺`-equivariance. -/
theorem isGood_rootLift_simple (i : q.pinning.base.support) (c : F) :
    IsGood sym S (rootLift sym S i c) := by
  unfold IsGood
  rw [← map_cellPoint_nhds q M, eventually_map]
  have hcont : Tendsto (fun x => 1 + negSimpleCoord q i x * c) (𝓝 (cellOrigin q)) (𝓝 1) :=
    (continuous_const.add ((continuous_negSimpleCoord q i).mul continuous_const)).tendsto' _ _
      (by show 1 + negSimpleCoord q i (cellOrigin q) * c = 1
          rw [negSimpleCoord_origin, zero_mul, add_zero])
  filter_upwards [eventually_eq_pow sym.isOpen_range_pow hcont] with x ⟨z, hz⟩
  rw [rightHom_rootLift, ← rootPoint_neg M, ← rootLift_neg, cellPoint_eq]
  obtain ⟨hmem, hσ⟩ := sigma_rootLift_mul sym S i (negProd_mem q M x) x.2.1 (posProd_mem q M x)
    (negProd_mul_mem q M i x) z hz
  rw [(sigma_mul_right sym S hmem (rootPoint_mem q M (simple_mem_posRoots q i) (-c))).2, hσ,
    sPlus_rootPoint sym S (simple_mem_posRoots q i)]

/-- `x̃_{-i}(e)` is good for a simple root `i`: conjugation by `x_{-i}(e)` is the right rank-one
exchange followed by the exact left `U⁻`-equivariance. -/
theorem isGood_rootLift_negSimple (i : q.pinning.base.support) (e : F) :
    IsGood sym S (rootLift sym S (negIndex q.pinning.rootDatum i) e) := by
  unfold IsGood
  rw [← map_cellPoint_nhds q M, eventually_map]
  have hcont : Tendsto (fun x => 1 + -e * posSimpleCoord q i x) (𝓝 (cellOrigin q)) (𝓝 1) :=
    (continuous_const.add (continuous_const.mul (continuous_posSimpleCoord q i))).tendsto' _ _
      (by show 1 + -e * posSimpleCoord q i (cellOrigin q) = 1
          rw [posSimpleCoord_origin, mul_zero, add_zero])
  filter_upwards [eventually_eq_pow sym.isOpen_range_pow hcont] with x ⟨z, hz⟩
  rw [rightHom_rootLift, ← rootPoint_neg M, ← rootLift_neg, cellPoint_eq]
  obtain ⟨hmem, hσ⟩ := sigma_mul_rootLift sym S i (negProd_mem q M x) x.2.1 (posProd_mem q M x)
    (rootPoint_mul_posProd_mem q M i x) z hz
  rw [mul_assoc (rootPoint q M (negIndex q.pinning.rootDatum i) e),
    (sigma_mul_left sym S (rootPoint_mem q M (negIndex_mem_negRoots q i) e) hmem).2, hσ,
    sMinus_rootPoint sym S (negIndex_mem_negRoots q i)]
  simp only [mul_assoc]

/-- The lift `ñ_i` of the Weyl point is good. -/
theorem isGood_weylLift (i : q.pinning.base.support) : IsGood sym S (weylLift sym S i) := by
  have e : weylLift sym S i = rootLift sym S i 1 *
      rootLift sym S (negIndex q.pinning.rootDatum i) (-1) * rootLift sym S i 1 := by
    simp only [weylLift, FullSteinbergGroup.weylWord, SteinbergPresentationData.weylWord, map_mul]
    simp only [chevalleySteinbergData_opposite, Units.val_one, inv_one]
    rfl
  rw [isGood_iff, e]
  exact mul_mem (mul_mem (isGood_rootLift_simple sym S i 1) (isGood_rootLift_negSimple sym S i (-1)))
    (isGood_rootLift_simple sym S i 1)

/-- Weyl conjugation preserves goodness of root lifts. -/
theorem isGood_rootLift_reflectionPerm {j : q.pinning.rootIndex}
    (hj : ∀ s, IsGood sym S (rootLift sym S j s)) (i : q.pinning.base.support) (s : F) :
    IsGood sym S (rootLift sym S (q.pinning.rootDatum.reflectionPerm i j) s) := by
  obtain ⟨ε, hε⟩ := exists_conj_rootLift sym S i j
  have e : rootLift sym S (q.pinning.rootDatum.reflectionPerm i j) s =
      weylLift sym S i * rootLift sym S j (((ε : ℤ) : F) * s) * (weylLift sym S i)⁻¹ := by
    rw [hε, ← mul_assoc, ← Int.cast_mul, ← Units.val_mul, Int.units_mul_self, Units.val_one,
      Int.cast_one, one_mul]
  rw [e, isGood_iff]
  exact mul_mem (mul_mem (isGood_weylLift sym S i) (hj _)) (inv_mem (isGood_weylLift sym S i))

/-- Every root lift is good. -/
theorem isGood_rootLift (α : q.pinning.rootIndex) (s : F) : IsGood sym S (rootLift sym S α s) := by
  let P : q.pinning.rootIndex → Prop := fun j => ∀ s, IsGood sym S (rootLift sym S j s)
  suffices hP : P α ∧ P (q.pinning.rootDatum.reflectionPerm α α) from hP.1 s
  refine q.pinning.base.induction_reflect (p := fun j => P j ∧
    P (q.pinning.rootDatum.reflectionPerm j j)) α ?_ ?_ ?_
  · rintro j ⟨h1, h2⟩
    refine ⟨h2, ?_⟩
    rwa [reflectionPerm_self_self]
  · intro i hi
    exact ⟨isGood_rootLift_simple sym S ⟨i, hi⟩, isGood_rootLift_negSimple sym S ⟨i, hi⟩⟩
  · rintro j k ⟨h1, h2⟩ hk
    refine ⟨isGood_rootLift_reflectionPerm sym S h1 ⟨k, hk⟩, ?_⟩
    rw [reflectionPerm_self_reflectionPerm]
    exact isGood_rootLift_reflectionPerm sym S h2 ⟨k, hk⟩

/-- Every element of the image of the full Steinberg group is good. -/
theorem isGood_steinbergLift (g : FullSteinbergGroup F (chevalleySteinbergData CD .atLeastTwo)) :
    IsGood sym S (steinbergLift sym S g) := by
  have hle : (⊤ : Subgroup (FullSteinbergGroup F (chevalleySteinbergData CD .atLeastTwo))) ≤
      (goodSubgroup sym S).comap (steinbergLift sym S) := by
    rw [← PresentedGroup.closure_range_of, Subgroup.closure_le]
    rintro _ ⟨⟨α, s⟩, rfl⟩
    exact isGood_rootLift sym S α s
  exact hle (Subgroup.mem_top g)

omit [IsTopologicalRing F] [IsOpenUnits F] in
/-- An element of the cover over a point of `T(F)` commutes with the distinguished section on
`n`-th powers. -/
theorem conj_sectionLift_of_mem_powerSubgroup (Y : Cover sym S) (t₁ : rationalPoints p.torus.toGrp)
    (hY : (extension sym S).rightHom Y = torusMap (p.derivedCoverChoice d π h) t₁)
    {t : rationalPoints p.torus.toGrp} (ht : t ∈ TorusSymbol.powerSubgroup p.torus n) :
    Y * sectionLift sym S t * Y⁻¹ = sectionLift sym S t := by
  obtain ⟨s, rfl⟩ := TorusSymbol.mem_powerSubgroup.mp ht
  set c := sectionLift sym S (s ^ n) * (sectionLift sym S s ^ n)⁻¹
  have hc : c ∈ Subgroup.center (Cover sym S) := by
    apply central sym S
    rw [(extension sym S).range_inl_eq_ker_rightHom, MonoidHom.mem_ker, map_mul, map_inv, map_pow,
      rightHom_sectionLift, rightHom_sectionLift, torusMap_pow, mul_inv_cancel]
  have hpow : (Y * sectionLift sym S s * Y⁻¹) ^ n = sectionLift sym S s ^ n := by
    refine pow_eq_pow_of_rightHom_eq sym S ?_
    rw [map_mul, map_mul, map_inv, hY, rightHom_sectionLift, (torusMap_commute t₁ s).eq,
      mul_inv_cancel_right]
  have e : sectionLift sym S (s ^ n) = c * sectionLift sym S s ^ n := by
    simp only [c, inv_mul_cancel_right]
  rw [e, ← mul_assoc, Subgroup.mem_center_iff.mp hc Y, mul_assoc c, mul_assoc c, ← conj_pow,
    hpow]

/-- An element of the cover over a point of `T(F)` is good. -/
theorem isGood_of_rightHom_eq_torusMap (Y : Cover sym S) (t₁ : rationalPoints p.torus.toGrp)
    (hY : (extension sym S).rightHom Y = torusMap (p.derivedCoverChoice d π h) t₁) :
    IsGood sym S Y := by
  have : IsAffine p.torus.toGrp.X.left := TorusSymbol.isAffine_left p.isSplitTorus
  have hO : IsOpen (TorusSymbol.powerSubgroup p.torus n : Set (rationalPoints p.torus.toGrp)) :=
    SymbolTorusCover.isOpen_powerSubgroup sym p.isSplitTorus
  have hT : ∀ᶠ x in 𝓝 (cellOrigin q), x.2.1 ∈ TorusSymbol.powerSubgroup p.torus n :=
    (continuous_fst.comp continuous_snd).continuousAt.preimage_mem_nhds
      (hO.mem_nhds (one_mem _))
  unfold IsGood
  rw [← map_cellPoint_nhds q M, eventually_map, hY]
  filter_upwards [hT] with x hx
  set T := torusMap (p.derivedCoverChoice d π h)
  have hV := negProd_mem q M x
  have hU := posProd_mem q M x
  set V := (List.ofFn fun r => rootPoint q M (negOrder q r) (x.1 r)).prod
  set U := (List.ofFn fun r => rootPoint q M (posOrder q r) (x.2.2 r)).prod
  have e2 : T t₁ * (V * T x.2.1 * U) * (T t₁)⁻¹ =
      (T t₁ * V * (T t₁)⁻¹) * T x.2.1 * (T t₁ * U * (T t₁)⁻¹) := by
    calc T t₁ * (V * T x.2.1 * U) * (T t₁)⁻¹
        = (T t₁ * V * (T t₁)⁻¹) * (T t₁ * T x.2.1 * (T t₁)⁻¹) * (T t₁ * U * (T t₁)⁻¹) := by
          group
      _ = _ := by rw [(torusMap_commute t₁ x.2.1).eq, mul_inv_cancel_right]
  rw [cellPoint_eq, e2,
    (sigma_cell sym S (torusMap_conj_mem sym S _ t₁ hV) x.2.1 (torusMap_conj_mem sym S _ t₁ hU)).2,
    (sigma_cell sym S hV x.2.1 hU).2, sMinus_torus_conj sym S Y t₁ hY hV,
    sPlus_torus_conj sym S Y t₁ hY hU]
  have hcomm := conj_sectionLift_of_mem_powerSubgroup sym S Y t₁ hY hx
  have hcomm' : Y⁻¹ * sectionLift sym S x.2.1 * Y = sectionLift sym S x.2.1 := by
    calc Y⁻¹ * sectionLift sym S x.2.1 * Y
        = Y⁻¹ * (Y * sectionLift sym S x.2.1 * Y⁻¹) * Y := by rw [hcomm]
      _ = sectionLift sym S x.2.1 := by group
  calc Y * sMinus sym S V * Y⁻¹ * sectionLift sym S x.2.1 * (Y * sPlus sym S U * Y⁻¹)
      = Y * sMinus sym S V * (Y⁻¹ * sectionLift sym S x.2.1 * Y) * sPlus sym S U * Y⁻¹ := by group
    _ = _ := by rw [hcomm']; group

/-- **Every element of the cover is good.** The cover is generated by the image of the full
Steinberg group and the image of the torus cover. -/
theorem isGood (x : Cover sym S) : IsGood sym S x := by
  obtain ⟨g, y, rfl⟩ := SplitK2CoverPushout.exists_eq_steinbergLift_mul_torusLift S _ x
  rw [isGood_iff]
  exact mul_mem (isGood_steinbergLift sym S g) (isGood_of_rightHom_eq_torusMap sym S _ _
    (SplitK2CoverPushout.rightHom_torusLift S _ y))

/-! ### Left compatibility with root lifts -/

variable (q M) in
/-- Ordered products of root points depend continuously on their parameters. -/
theorem continuous_prod_ofFn {X : Type*} [TopologicalSpace X] {m : ℕ}
    (f : Fin m → q.pinning.rootIndex) {a : X → Fin m → F} (ha : Continuous a) :
    Continuous fun x => (List.ofFn fun r => rootPoint q M (f r) (a x r)).prod := by
  have := isTopologicalGroup_points p
  simp only [List.ofFn_eq_map]
  exact continuous_list_prod _ fun r _ =>
    (continuous_rootPoint q M (f r)).comp ((continuous_apply r).comp ha)

/-- A root `α` is *left compatible* when `σ(x_α(c) g) = x̃_α(c) σ(g)` for `(c, g)` near
`(0, 1)`. -/
def IsLeftCompatible (α : q.pinning.rootIndex) : Prop :=
  ∀ᶠ cg in 𝓝 ((0 : F), (1 : rationalPoints G)),
    sigma sym S (rootPoint q M α cg.1 * cg.2) = rootLift sym S α cg.1 * sigma sym S cg.2

variable (q M) in
/-- Near `(x₀, 1)` the second coordinate lies in the big cell. -/
theorem eventually_snd_mem_bigCell {X : Type*} [TopologicalSpace X] (x₀ : X) :
    ∀ᶠ xg : X × rationalPoints G in 𝓝 (x₀, 1), xg.2 ∈ bigCell (q := q) (M := M) :=
  (continuous_snd.tendsto (x₀, (1 : rationalPoints G))).eventually (bigCell_mem_nhds q M)

/-- Negative roots are left compatible, exactly, by left `U⁻`-equivariance of `σ`. -/
theorem isLeftCompatible_of_not_isPos {α : q.pinning.rootIndex}
    (hα : ¬ q.pinning.base.IsPos α) : IsLeftCompatible sym S α := by
  filter_upwards [eventually_snd_mem_bigCell q M (0 : F)] with cg hg
  rw [(sigma_mul_left sym S (rootPoint_mem q M hα cg.1) hg).2, sMinus_rootPoint sym S hα]

/-- Simple roots are left compatible, by the left rank-one exchange on the big cell. -/
theorem isLeftCompatible_simple (i : q.pinning.base.support) :
    IsLeftCompatible sym S (i : q.pinning.rootIndex) := by
  unfold IsLeftCompatible
  rw [← map_prodMap_cellPoint_right q M (0 : F), eventually_map]
  have hcont : Tendsto (fun cx : F × CellDomain q => 1 + negSimpleCoord q i cx.2 * cx.1)
      (𝓝 ((0 : F), cellOrigin q)) (𝓝 1) :=
    (continuous_const.add (((continuous_negSimpleCoord q i).comp continuous_snd).mul
      continuous_fst)).tendsto' _ _
      (by show 1 + negSimpleCoord q i (cellOrigin q) * 0 = 1; rw [mul_zero, add_zero])
  filter_upwards [eventually_eq_pow sym.isOpen_range_pow hcont] with cx ⟨z, hz⟩
  change sigma sym S (rootPoint q M i cx.1 * cellPoint q M cx.2) =
    rootLift sym S i cx.1 * sigma sym S (cellPoint q M cx.2)
  rw [cellPoint_eq]
  exact (sigma_rootLift_mul sym S i (negProd_mem q M cx.2) cx.2.2.1 (posProd_mem q M cx.2)
    (negProd_mul_mem q M i cx.2) z hz).2

/-- Weyl conjugation preserves left compatibility: conjugate by the good element `ñ_i`. -/
theorem isLeftCompatible_reflectionPerm {j : q.pinning.rootIndex}
    (hj : IsLeftCompatible sym S j) (i : q.pinning.base.support) :
    IsLeftCompatible sym S (q.pinning.rootDatum.reflectionPerm i j) := by
  have := isTopologicalGroup_points p
  obtain ⟨ε, hε⟩ := exists_conj_rootLift sym S i j
  set w := weylLift sym S i
  set nG := (extension sym S).rightHom w
  set e : F := ((ε : ℤ) : F)
  have hee : ∀ c : F, e * (e * c) = c := fun c => by
    rw [← mul_assoc, ← Int.cast_mul, ← Units.val_mul, Int.units_mul_self, Units.val_one,
      Int.cast_one, one_mul]
  have hεG : ∀ s, nG * rootPoint q M j s * nG⁻¹ =
      rootPoint q M (q.pinning.rootDatum.reflectionPerm i j) (e * s) := fun s => by
    have h0 := congrArg (extension sym S).rightHom (hε s)
    rwa [map_mul, map_mul, map_inv, rightHom_rootLift, rightHom_rootLift] at h0
  have hφ : Tendsto (fun cg : F × rationalPoints G => (e * cg.1, nG⁻¹ * cg.2 * nG))
      (𝓝 ((0 : F), (1 : rationalPoints G))) (𝓝 ((0 : F), (1 : rationalPoints G))) :=
    ((continuous_const.mul continuous_fst).prodMk
      ((continuous_const.mul continuous_snd).mul continuous_const)).tendsto' _ _
      (by show (e * 0, nG⁻¹ * 1 * nG) = ((0 : F), (1 : rationalPoints G))
          rw [mul_zero, mul_one, inv_mul_cancel])
  have hψ : Tendsto (fun cg : F × rationalPoints G =>
      rootPoint q M j (e * cg.1) * (nG⁻¹ * cg.2 * nG))
      (𝓝 ((0 : F), (1 : rationalPoints G))) (𝓝 1) :=
    (((continuous_rootPoint q M j).comp (continuous_const.mul continuous_fst)).mul
      ((continuous_const.mul continuous_snd).mul continuous_const)).tendsto' _ _
      (by show rootPoint q M j (e * 0) * (nG⁻¹ * 1 * nG) = 1
          rw [mul_zero, rootPoint_zero, mul_one, inv_mul_cancel, one_mul])
  have hg : Tendsto (fun cg : F × rationalPoints G => cg.2)
      (𝓝 ((0 : F), (1 : rationalPoints G))) (𝓝 1) :=
    continuous_snd.tendsto ((0 : F), (1 : rationalPoints G))
  filter_upwards [hφ.eventually hj, hψ.eventually (isGood sym S w),
    hg.eventually (isGood sym S w⁻¹)] with cg h1 h2 h3
  rw [map_inv, inv_inv] at h3
  have e0 : rootPoint q M (q.pinning.rootDatum.reflectionPerm i j) cg.1 * cg.2 =
      nG * (rootPoint q M j (e * cg.1) * (nG⁻¹ * cg.2 * nG)) * nG⁻¹ := by
    rw [← hee cg.1, ← hεG, hee]
    group
  have e1 : rootLift sym S (q.pinning.rootDatum.reflectionPerm i j) cg.1 =
      w * rootLift sym S j (e * cg.1) * w⁻¹ := by
    rw [hε, hee]
  rw [e0, h2, h1, h3, e1]
  group

/-- **Every root is left compatible.** -/
theorem isLeftCompatible (α : q.pinning.rootIndex) : IsLeftCompatible sym S α := by
  suffices hP : IsLeftCompatible sym S α ∧
      IsLeftCompatible sym S (q.pinning.rootDatum.reflectionPerm α α) from hP.1
  refine q.pinning.base.induction_reflect (p := fun j => IsLeftCompatible sym S j ∧
    IsLeftCompatible sym S (q.pinning.rootDatum.reflectionPerm j j)) α ?_ ?_ ?_
  · rintro j ⟨h1, h2⟩
    refine ⟨h2, ?_⟩
    rw [reflectionPerm_self_self]
    exact h1
  · intro i hi
    exact ⟨isLeftCompatible_simple sym S ⟨i, hi⟩,
      isLeftCompatible_of_not_isPos sym S (negIndex_mem_negRoots q ⟨i, hi⟩)⟩
  · rintro j k ⟨h1, h2⟩ hk
    refine ⟨isLeftCompatible_reflectionPerm sym S h1 ⟨k, hk⟩, ?_⟩
    rw [reflectionPerm_self_reflectionPerm]
    exact isLeftCompatible_reflectionPerm sym S h2 ⟨k, hk⟩

/-- **Left compatibility with ordered products of root points**, for parameters near `0` and
`g` near `1`. -/
theorem eventually_sigma_prod_mul {m : ℕ} (f : Fin m → q.pinning.rootIndex) :
    ∀ᶠ bg in 𝓝 ((0 : Fin m → F), (1 : rationalPoints G)),
      sigma sym S ((List.ofFn fun r => rootPoint q M (f r) (bg.1 r)).prod * bg.2) =
        (List.ofFn fun r => rootLift sym S (f r) (bg.1 r)).prod * sigma sym S bg.2 := by
  induction m with
  | zero => exact Filter.Eventually.of_forall fun bg => by simp
  | succ m ih =>
    have := isTopologicalGroup_points p
    have hT : Tendsto (fun bg : (Fin (m + 1) → F) × rationalPoints G =>
        ((fun r : Fin m => bg.1 r.succ), bg.2))
        (𝓝 ((0 : Fin (m + 1) → F), (1 : rationalPoints G)))
        (𝓝 ((0 : Fin m → F), (1 : rationalPoints G))) :=
      ((continuous_pi fun r => (continuous_apply r.succ).comp continuous_fst).prodMk
        continuous_snd).tendsto' _ _ rfl
    have hP : Tendsto (fun bg : (Fin (m + 1) → F) × rationalPoints G =>
        (bg.1 0, (List.ofFn fun r : Fin m => rootPoint q M (f r.succ) (bg.1 r.succ)).prod * bg.2))
        (𝓝 ((0 : Fin (m + 1) → F), (1 : rationalPoints G)))
        (𝓝 ((0 : F), (1 : rationalPoints G))) := by
      refine (((continuous_apply 0).comp continuous_fst).prodMk
        ((continuous_prod_ofFn q M (fun r : Fin m => f r.succ)
          (a := fun bg : (Fin (m + 1) → F) × rationalPoints G => fun r : Fin m => bg.1 r.succ)
          (continuous_pi fun r => (continuous_apply r.succ).comp continuous_fst)).mul
            continuous_snd)).tendsto' _ _ ?_
      show ((0 : Fin (m + 1) → F) 0,
        (List.ofFn fun r : Fin m => rootPoint q M (f r.succ) ((0 : Fin (m + 1) → F) r.succ)).prod *
          1) = ((0 : F), (1 : rationalPoints G))
      simp only [Pi.zero_apply, rootPoint_zero, List.ofFn_const, List.prod_replicate, one_pow,
        mul_one]
    filter_upwards [hT.eventually (ih (fun r => f r.succ)),
      hP.eventually (isLeftCompatible sym S (f 0))] with bg h1 h2
    rw [List.ofFn_succ, List.prod_cons, List.ofFn_succ, List.prod_cons,
      mul_assoc (rootPoint q M (f 0) (bg.1 0)), h2, h1,
      mul_assoc (rootLift sym S (f 0) (bg.1 0))]

/-! ### Local multiplicativity -/

/-- **The section `σ` is multiplicative near `(1, 1)`.** -/
theorem eventually_sigma_mul :
    ∀ᶠ gh in 𝓝 ((1 : rationalPoints G), (1 : rationalPoints G)),
      sigma sym S (q := q) (M := M) (gh.1 * gh.2) =
        sigma sym S gh.1 * sigma sym S gh.2 := by
  have := isTopologicalGroup_points p
  have : IsAffine p.torus.toGrp.X.left := TorusSymbol.isAffine_left p.isSplitTorus
  rw [← map_prodMap_cellPoint_left q M (1 : rationalPoints G), eventually_map]
  have hO : IsOpen (TorusSymbol.powerSubgroup p.torus n : Set (rationalPoints p.torus.toGrp)) :=
    SymbolTorusCover.isOpen_powerSubgroup sym p.isSplitTorus
  have hT : ∀ᶠ xg in 𝓝 (cellOrigin q, (1 : rationalPoints G)),
      xg.1.2.1 ∈ TorusSymbol.powerSubgroup p.torus n :=
    ((continuous_fst.comp continuous_snd).comp continuous_fst).continuousAt.preimage_mem_nhds
      (hO.mem_nhds (one_mem _))
  have hU : Tendsto (fun xg : CellDomain q × rationalPoints G =>
      (List.ofFn fun r => rootPoint q M (posOrder q r) (xg.1.2.2 r)).prod * xg.2)
      (𝓝 (cellOrigin q, (1 : rationalPoints G))) (𝓝 1) :=
    ((continuous_prod_ofFn q M (fun r => (posOrder q r : q.pinning.rootIndex))
      (continuous_snd.comp (continuous_snd.comp continuous_fst))).mul
        continuous_snd).tendsto' _ _
      (by show (List.ofFn fun r => rootPoint q M (posOrder q r)
              ((0 : Fin (posList q).length → F) r)).prod * 1 = 1
          rw [prod_ofFn_rootPoint_zero, mul_one])
  have hB : Tendsto (fun xg : CellDomain q × rationalPoints G => (xg.1.2.2, xg.2))
      (𝓝 (cellOrigin q, (1 : rationalPoints G)))
      (𝓝 ((0 : Fin (posList q).length → F), (1 : rationalPoints G))) :=
    ((continuous_snd.comp (continuous_snd.comp continuous_fst)).prodMk
      continuous_snd).tendsto' _ _ rfl
  filter_upwards [hT, hU.eventually (bigCell_mem_nhds q M),
    hB.eventually (eventually_sigma_prod_mul sym S (fun r => (posOrder q r : q.pinning.rootIndex)))]
    with xg ht hΩ hL
  change sigma sym S (cellPoint q M xg.1 * xg.2) =
    sigma sym S (cellPoint q M xg.1) * sigma sym S xg.2
  rw [cellPoint_eq, (sigma_cell sym S (negProd_mem q M xg.1) xg.1.2.1 (posProd_mem q M xg.1)).2]
  have e : (List.ofFn fun r => rootPoint q M (negOrder q r) (xg.1.1 r)).prod *
        torusMap (p.derivedCoverChoice d π h) xg.1.2.1 *
        (List.ofFn fun r => rootPoint q M (posOrder q r) (xg.1.2.2 r)).prod * xg.2 =
      (List.ofFn fun r => rootPoint q M (negOrder q r) (xg.1.1 r)).prod *
        (torusMap (p.derivedCoverChoice d π h) xg.1.2.1 *
          ((List.ofFn fun r => rootPoint q M (posOrder q r) (xg.1.2.2 r)).prod * xg.2)) := by
    simp only [mul_assoc]
  rw [e, (sigma_mul_left sym S (negProd_mem q M xg.1) (sigma_torus_mul sym S ht hΩ).1).2,
    (sigma_torus_mul sym S ht hΩ).2, hL,
    sPlus_prod_ofFn sym S _ (fun r => (posOrder q r).2)]
  simp only [mul_assoc]

end Langlands.Covering.BrylinskiDeligne.SymbolSplitCover
