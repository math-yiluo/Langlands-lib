import Langlands.Geometry.Building.Admissible.ApartmentEmbedding.ChartTranslation
import Langlands.Geometry.Building.AffineIwahoriTitsBuildingProof
import Langlands.Geometry.Building.AffineWeylFacetFixing
import Langlands.Geometry.Building.IwasawaDecompositionProof
import Langlands.GroupScheme.Rational.MinimalStandardDynamicComparison
import Langlands.GroupScheme.Rational.GenericCocharacter
import Langlands.BruhatTits.Unipotent.CocharacterEscape
import Langlands.BruhatTits.IntegralModels.DepthZeroInduction
import Langlands.Representation.Aubert.General.RationalOppositeChamber

/-! # Convex subsets preserved by the maximal split torus -/

noncomputable section
universe u

open CategoryTheory AlgebraicGeometry TensorProduct Filter Topology
open scoped CategoryTheory.MonObj ValuativeRel
open Langlands.GroupScheme Langlands.GroupScheme.RealTorusSpace
open Langlands.AlgebraicGeometry.PointTopology
open Langlands.BruhatTits.DynamicUnipotentContainment

namespace Langlands.Geometry.Building.ParahoricBuildingData

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000
set_option maxRecDepth 12000
set_option synthInstance.maxHeartbeats 120000

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
  (P : ParahoricBuildingData G)

private theorem exists_unipotent_apartmentMap (hP : P.SatisfiesApartmentAxioms)
    (ν : cocharacterLattice P.S) (hν : IsGenericCocharacter P.i ν) (y : P.ReducedBuilding) :
    ∃ (u : rationalPoints G) (a : P.Apartment),
      u ∈ unipotentPoints (CommGroupScheme.groupHom ν ≫ P.i) ∧ y = u • P.apartmentMap a := by
  obtain ⟨g, x, rfl⟩ := P.exists_smul_apartmentMap y
  obtain ⟨c, hc, hx⟩ :=
    hP.isAffineRootSystem_affineRoots.isLocallyFiniteReflectionArrangement.exists_regularPoint_closure x
  have hC : AffineRootSystem.IsChamber P.affineRoots
      (AffineRootSystem.facet P.affineRoots c) := ⟨c, hc, rfl⟩
  obtain ⟨u, hu, n, p, hp, hfac⟩ :=
    iwasawaDecomposition F G P Langlands.BruhatTits.IntegralModels.henselianLocalRing_integer
      inferInstance hP _ ν hC hν g
  have hpx : p • P.apartmentMap x = P.apartmentMap x :=
    P.mem_fixer.1 (parahoric_le_fixer_of_mem_facetClosure hP hx hp)
  rw [standardUnipotentPoints, standardUnipotent_empty_eq_dynamic P.i ν
      P.isConnectedReductive P.isMaximalSplitTorus] at hu
  refine ⟨u, n • x, hu, ?_⟩
  rw [hfac, mul_smul, hpx, mul_smul, P.normalizer_smul_apartmentMap]

private theorem eventually_fixes (hO : P.HasBoundedOpenStabilizers)
    (χ : (Gm (Spec (CommRingCat.of F))).toGrp ⟶ G) (t : Fˣ)
    (ht : Tendsto (fun n : ℕ => (t : F) ^ n) atTop (𝓝 0))
    (u : rationalPoints G) (hu : u ∈ unipotentPoints χ) (x : P.ReducedBuilding) :
    ∀ᶠ n : ℕ in atTop, (cocharPoint χ t ^ n * u * (cocharPoint χ t ^ n)⁻¹) • x = x := by
  let : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
  let : TopologicalSpace (rationalPoints G) := rationalPointTopology F G.X
  have he := eventually_cocharPoint_pow_conj_mem_ambient χ t ht {u} isCompact_singleton
    (Set.singleton_subset_iff.mpr hu) (P.compactStabilizer x)
    ((hO x).1.mem_nhds (P.compactStabilizer x).one_mem)
  exact he.mono fun _ hn => (P.mem_compactStabilizer.mp (hn u rfl)).2

private theorem exists_torus_translation (s : rationalPoints P.S.toGrp) :
    ∃ v : TranslationSpace P.i, ∀ x : P.Apartment,
      rationalPoints.map P.i s • P.apartmentMap x = P.apartmentMap (v +ᵥ x) := by
  refine ⟨Submodule.Quotient.mk (P.translation (rationalPoints.map P.centralizer.s s)).toAdd,
    fun x => ?_⟩
  have h := P.centralizer_smul_apartmentMap (rationalPoints.map P.centralizer.s s) x
  rw [← rationalPoints.map_comp_apply, P.centralizer.comp_eq] at h
  exact h

private theorem fix_opposite {H X : Type*} [Group H] [MulAction H X]
    (g u : H) (x : X) (h : (g ^ 2 * u * (g ^ 2)⁻¹) • x = x) :
    (g * u * g⁻¹) • (g⁻¹ • x) = g⁻¹ • x := by
  apply MulAction.injective g
  dsimp only
  rw [smul_inv_smul, ← mul_smul, ← mul_smul]
  convert h using 2
  group
  rw [zpow_two]

private theorem opposite_midpoint {V X : Type*} [AddCommGroup V] [Module ℝ V] [AddTorsor V X]
    (v : V) (a b : X) :
    AffineMap.lineMap (v +ᵥ a) (-v +ᵥ b) (1 / 2 : ℝ) = AffineMap.lineMap a b (1 / 2 : ℝ) := by
  have h : AffineMap.lineMap v (-v) (1 / 2 : ℝ) = 0 := by
    rw [AffineMap.lineMap_apply_module]
    module
  rw [← AffineMap.lineMap_vadd_lineMap, h, zero_vadd]

/-- Convexity tested by affine segments in every translated chart of the reduced building. -/
def IsChartConvex (Y : Set P.ReducedBuilding) : Prop :=
  ∀ (g : rationalPoints G) (a b : P.Apartment),
    g • P.apartmentMap a ∈ Y → g • P.apartmentMap b ∈ Y →
    ∀ t ∈ Set.Icc (0 : ℝ) 1, g • P.apartmentMap (AffineMap.lineMap a b t) ∈ Y

variable (Y : Set P.ReducedBuilding)
  (hT : ∀ (s : rationalPoints P.S.toGrp) y, y ∈ Y → rationalPoints.map P.i s • y ∈ Y)
  (hC : P.IsChartConvex Y)

include hT hC in
private theorem exists_apartmentMap_mem (hP : P.SatisfiesApartmentAxioms)
    (hO : P.HasBoundedOpenStabilizers) (hne : Y.Nonempty) : ∃ x, P.apartmentMap x ∈ Y := by
  obtain ⟨y, hy⟩ := hne
  let : Smooth G.X.hom := P.isConnectedReductive.smooth
  obtain ⟨ν, hν⟩ := P.isMaximalSplitTorus.isSplitSubtorus.1.exists_genericCocharacter P.i
  obtain ⟨u, a, hu, ha⟩ := P.exists_unipotent_apartmentMap hP ν hν y
  obtain ⟨w, b, hw, hb⟩ := P.exists_unipotent_apartmentMap hP (-ν) (hν.neg _ _) y
  rw [groupHom_neg_comp_eq_oppositeCocharacter] at hw
  let χ := CommGroupScheme.groupHom ν ≫ P.i
  obtain ⟨t, ht⟩ := exists_unit_tendsto_pow_zero (F := F)
  let z : rationalPoints G := cocharPoint χ t
  let c := P.apartmentMap (AffineMap.lineMap a b (1 / 2 : ℝ))
  have hplus (x : P.ReducedBuilding) : ∀ᶠ n : ℕ in atTop, (z ^ n * u * (z ^ n)⁻¹) • x = x :=
    P.eventually_fixes hO χ t ht u hu x
  have hminus (x : P.ReducedBuilding) : ∀ᶠ n : ℕ in atTop, ((z ^ n)⁻¹ * w * z ^ n) • x = x := by
    simpa only [cocharPoint_inverseCocharacter, inv_pow, inv_inv] using
      P.eventually_fixes hO (Dynamic.inverseCocharacter χ) t ht w hw x
  have h2 : Tendsto (fun n : ℕ => n * 2) atTop atTop :=
    tendsto_atTop_mono (fun n => by dsimp; omega) tendsto_id
  obtain ⟨n, hpc, hmc, hpy, hma⟩ := ((hplus c).and ((hminus c).and
    ((h2.eventually (hplus y)).and (h2.eventually (hminus (P.apartmentMap a)))))).exists
  let g := z ^ n
  let k := g * u * g⁻¹
  let j := g⁻¹ * w * g
  have hky : k • (g⁻¹ • y) = g⁻¹ • y := fix_opposite g u y (by rw [pow_mul] at hpy; exact hpy)
  have hja : j • (g • P.apartmentMap a) = g • P.apartmentMap a := by
    have h := fix_opposite g⁻¹ w (P.apartmentMap a) (by
      rw [inv_pow, inv_inv]; rw [pow_mul] at hma; exact hma)
    simpa only [inv_inv] using h
  let s := CocharacterUniformizer.cocharacterPoints F P.S ν t ^ n
  have hsg : rationalPoints.map P.i s = g := by
    unfold s g z χ
    rw [map_pow, cocharPoint_comp_eq_map_cocharacterPoints]
  obtain ⟨v, hv⟩ := P.exists_torus_translation s
  rw [hsg] at hv
  have hgb : P.apartmentMap (-v +ᵥ b) = g⁻¹ • P.apartmentMap b := by
    rw [eq_inv_smul_iff, hv, vadd_neg_vadd]
  have h₁ : (k * j) • P.apartmentMap (v +ᵥ a) ∈ Y := by
    rw [← hv, mul_smul, hja, show k = g * u * g⁻¹ from rfl, mul_smul, inv_smul_smul,
      mul_smul, ← ha, ← hsg]
    exact hT s y hy
  have h₂ : (k * j) • P.apartmentMap (-v +ᵥ b) ∈ Y := by
    rw [hgb, mul_smul, show j = g⁻¹ * w * g from rfl, mul_smul (g⁻¹ * w) g, smul_inv_smul,
      mul_smul g⁻¹ w, ← hb, hky, ← hsg, ← map_inv]
    exact hT s⁻¹ y hy
  have h := hC (k * j) _ _ h₁ h₂ (1 / 2) (by constructor <;> norm_num)
  rw [opposite_midpoint, mul_smul] at h
  change k • j • c ∈ Y at h
  rw [show j • c = c from hmc, show k • c = c from hpc] at h
  exact ⟨_, h⟩

include hT hC in
/-- A nonempty set containing segments in every chart and stable under the rational
points of the maximal split torus contains the entire apartment of that torus. -/
theorem apartmentMap_mem_of_torus_invariant_convex (hP : P.SatisfiesApartmentAxioms)
    (hO : P.HasBoundedOpenStabilizers) (hne : Y.Nonempty) (x : P.Apartment) :
    P.apartmentMap x ∈ Y := by
  obtain ⟨a, ha⟩ := P.exists_apartmentMap_mem Y hT hC hP hO hne
  let q := (rootAnnihilator P.i).mkQ
  obtain ⟨v, hv⟩ := (rootAnnihilator P.i).mkQ_surjective (x -ᵥ a)
  suffices ∀ (w : V P.S) (b : P.Apartment), P.apartmentMap b ∈ Y →
      P.apartmentMap (q w +ᵥ b) ∈ Y by
    have h := this v a ha
    rw [show q v = x -ᵥ a from hv, vsub_vadd] at h
    exact h
  intro w
  induction w using TensorProduct.inductionOn with
  | add u w hu hw =>
    intro b hb
    rw [map_add, ← vadd_vadd]
    exact hu _ (hw _ hb)
  | tmul r ν =>
    intro b hb
    let d := q ((-1 : ℝ) ⊗ₜ[ℤ] ν)
    have hi (m : ℤ) : P.apartmentMap ((m : ℝ) • d +ᵥ b) ∈ Y := by
      have h := hT (CocharacterUniformizer.latticeSection F P.S (Multiplicative.ofAdd (m • ν))) _ hb
      rw [P.latticeSection_smul_apartmentMap] at h
      change P.apartmentMap (q ((-1 : ℝ) ⊗ₜ[ℤ] (m • ν)) +ᵥ b) ∈ Y at h
      rw [TensorProduct.tmul_smul, ← Int.cast_smul_eq_zsmul ℝ, map_smul] at h
      exact h
    let n := ⌊-r⌋
    let t : ℝ := -r - n
    have ht : t ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨sub_nonneg.mpr (Int.floor_le (-r)), by dsimp only [t, n]; linarith [Int.lt_floor_add_one (-r)]⟩
    have hparam : AffineMap.lineMap (n : ℝ) ((n + 1 : ℤ) : ℝ) t = -r := by
      rw [AffineMap.lineMap_apply_ring', Int.cast_add, Int.cast_one]
      dsimp [t]
      ring
    have hseg := hC 1
    simp only [one_smul] at hseg
    have h := hseg _ _ (hi n) (hi (n + 1)) t ht
    have hline := (AffineMap.lineMap b (d +ᵥ b)).apply_lineMap (n : ℝ) ((n + 1 : ℤ) : ℝ) t
    rw [hparam] at hline
    simp only [AffineMap.lineMap_vadd_apply] at hline
    rw [← hline] at h
    have hr : r ⊗ₜ[ℤ] ν = (-r) • ((-1 : ℝ) ⊗ₜ[ℤ] ν) := by
      rw [TensorProduct.smul_tmul', smul_eq_mul, neg_mul_neg, mul_one]
    rw [hr, map_smul]
    exact h

end Langlands.Geometry.Building.ParahoricBuildingData
