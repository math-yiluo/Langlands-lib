import Langlands.Analysis.Local.QuotientCentralFactorProduct
import Langlands.Representation.RealReductive.ParabolicInducingSliceHaar
import Langlands.Representation.RealReductive.ParabolicLeviSliceCoordinates
import Langlands.Representation.RealReductive.CartanFullLevi
import Langlands.Representation.RealReductive.ConstantTerm
import Langlands.Representation.RealReductive.WeylIntegrationStatement
import Langlands.Representation.RealReductive.CartanSubgroupPolar
import Langlands.Representation.RealReductive.ParabolicNilradicalExpChart

/-! # The quotient by a θ-stable Cartan subgroup in Levi, nilradical and compact coordinates -/

noncomputable section

set_option autoImplicit false

namespace Langlands.RealReductive.ParabolicPair

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace
attribute [local instance] RealReductiveGroup.maximalCompactMeasurableSpace
  RealReductiveGroup.maximalCompactBorelSpace

open MeasureTheory MeasureTheory.Measure Langlands.QuotientIntegration RealReductiveGroup
open Langlands.LinearLieGroup
open scoped NNReal ENNReal

universe u v

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G} (P : ParabolicPair R) {𝔥 : LieSubalgebra ℝ R.lieAlgebra}

/-- The inclusion `⁰L → ⁰G` of the zero group of the Levi group `L = P.leviGroup`. -/
def leviZeroInclusion : P.leviGroup.zeroGroup →* R.zeroGroup :=
  P.leviSlice.subtype.comp P.leviZeroToSlice

@[simp] theorem coe_leviZeroInclusion (m : P.leviGroup.zeroGroup) :
    ((P.leviZeroInclusion m : R.zeroGroup) : G) = ((m : P.leviSubgroup) : G) :=
  rfl

theorem continuous_leviZeroInclusion : Continuous P.leviZeroInclusion :=
  continuous_subtype_val.comp P.continuous_leviZeroToSlice

/-- The exponential `A₀ → ⁰G` of the split directions whose exponentials lie in `⁰G`. -/
def splitSliceExp (y : P.splitPartSlice) : R.zeroGroup :=
  ⟨(P.splitPartExp y.val.toAdd : G), y.2⟩

@[simp] theorem coe_splitSliceExp (y : P.splitPartSlice) :
    ((P.splitSliceExp y : R.zeroGroup) : G) = (P.splitPartExp y.val.toAdd : G) :=
  rfl

theorem continuous_splitSliceExp : Continuous P.splitSliceExp :=
  ((continuous_subtype_val.comp P.continuous_splitPartExp).comp
    (continuous_subtype_val (p := fun y => y ∈ P.splitPartSlice))).subtype_mk _

/-- The map `(n, k) ↦ n k` from `N × K` to `⁰G`. -/
def nilradicalCompactMul (x : P.nilradicalSubgroup × R.maximalCompact) : R.zeroGroup :=
  P.inducingSliceCompactMul ((1, x.1), x.2)

@[simp] theorem coe_nilradicalCompactMul (x : P.nilradicalSubgroup × R.maximalCompact) :
    ((P.nilradicalCompactMul x : R.zeroGroup) : G) = (x.1 : G) * x.2 := by
  simp [nilradicalCompactMul]

theorem continuous_nilradicalCompactMul : Continuous P.nilradicalCompactMul :=
  P.continuous_inducingSliceCompactMul.comp
    ((continuous_const.prodMk continuous_fst).prodMk continuous_snd)

variable (h𝔥 : R.IsThetaStableCartan 𝔥)
  (hSplit : P.splitPart = (𝔥.toSubmodule ⊓ R.pSpace).map R.lieAlgebra.toSubmodule.subtype)

include h𝔥 hSplit

/-- An element of `⁰L` lies in the Cartan subgroup `T` of the Levi Cartan subalgebra exactly
when it lies in the Cartan subgroup `H` of `𝔥` in `⁰G`. -/
theorem leviZeroInclusion_mem_cartanSubgroup_iff (m : P.leviGroup.zeroGroup) :
    P.leviZeroInclusion m ∈ R.cartanSubgroup 𝔥 ↔
      m ∈ P.leviGroup.cartanSubgroup (P.leviCartan 𝔥) := by
  let L := P.leviGroup
  constructor
  · intro hm
    rw [L.mem_cartanSubgroup]
    intro Y hY
    apply (L.adjoint_eq_self_iff_commute _ _).mpr
    have h := (R.adjoint_eq_self_iff_commute _ _).mp (R.mem_cartanSubgroup.mp hm _ hY)
    exact h
  · intro hm
    rw [R.mem_cartanSubgroup]
    intro X hX
    apply (R.adjoint_eq_self_iff_commute _ _).mpr
    let XL := P.toLeviCartan h𝔥 hSplit ⟨X, hX⟩
    exact (L.adjoint_eq_self_iff_commute _ _).mp (L.mem_cartanSubgroup.mp hm _ XL.2)

theorem splitSliceExp_mem_cartanSubgroup (y : P.splitPartSlice) :
    P.splitSliceExp y ∈ R.cartanSubgroup 𝔥 := by
  rw [R.mem_cartanSubgroup]
  intro X hX
  apply (R.adjoint_eq_self_iff_commute _ _).mpr
  change Commute (R.toUnits (P.splitPartExp y.val.toAdd : G) : 𝔸) (X : 𝔸)
  rw [P.coe_splitPartExp, R.coe_toUnits_exp]
  apply Commute.exp_left
  have hY : ((y.val.toAdd : P.splitPart) : 𝔸) ∈
      (𝔥.toSubmodule ⊓ R.pSpace).map R.lieAlgebra.toSubmodule.subtype :=
    hSplit ▸ (y.val.toAdd).2
  obtain ⟨Z, hZ, hZY⟩ := Submodule.mem_map.mp hY
  change Commute ((y.val.toAdd : P.splitPart) : 𝔸) (X : 𝔸)
  rw [← hZY]
  exact R.commute_of_mem_thetaStableCartan h𝔥 hZ.1 hX

omit h𝔥 in
theorem mem_leviSlice_of_mem_cartanSubgroup (g : R.cartanSubgroup 𝔥) :
    (g : R.zeroGroup) ∈ P.leviSlice := by
  change ((g : R.zeroGroup) : G) ∈ P.leviSubgroup
  rw [P.mem_leviSubgroup]
  intro Y hY
  rw [hSplit] at hY
  obtain ⟨Z, hZ, rfl⟩ := Submodule.mem_map.mp hY
  have h := R.mem_cartanSubgroup.mp g.2 Z hZ.1
  rw [Subtype.ext_iff, R.coe_adjoint_apply, ← R.ad_apply] at h
  exact h

/-- **The product decomposition `H = T A₀`** of a θ-stable Cartan subgroup whose split part is
the split component of `P`: `(t, y) ↦ t exp y` is an isomorphism of topological groups from
`T × A₀` onto `H`, where `T` is the Cartan subgroup of the Levi Cartan subalgebra in `⁰L`. -/
def cartanLeviSplitEquiv :
    P.leviGroup.cartanSubgroup (P.leviCartan 𝔥) × P.splitPartSlice ≃ₜ* R.cartanSubgroup 𝔥 where
  toFun p := ⟨P.leviZeroInclusion p.1 * P.splitSliceExp p.2,
    mul_mem ((P.leviZeroInclusion_mem_cartanSubgroup_iff h𝔥 hSplit p.1).mpr p.1.2)
      (P.splitSliceExp_mem_cartanSubgroup h𝔥 hSplit p.2)⟩
  invFun g :=
    let q := P.leviSliceCoordinates.symm ⟨g, P.mem_leviSlice_of_mem_cartanSubgroup hSplit g⟩
    (⟨P.leviZeroGroupEquiv.symm q.1, by
      apply (P.leviZeroInclusion_mem_cartanSubgroup_iff h𝔥 hSplit _).mp
      have he : P.leviZeroInclusion (P.leviZeroGroupEquiv.symm q.1) =
          (g : R.zeroGroup) * (P.splitSliceExp q.2)⁻¹ := by
        apply Subtype.ext
        have h := congrArg (fun z : P.leviSlice => ((z : R.zeroGroup) : G))
          (P.leviSliceCoordinates.apply_symm_apply
            ⟨g, P.mem_leviSlice_of_mem_cartanSubgroup hSplit g⟩)
        simp only [coe_leviSliceCoordinates] at h
        change (q.1 : G) = ((g : R.zeroGroup) : G) * ((P.splitPartExp q.2.val.toAdd : G))⁻¹
        rw [← h, mul_inv_cancel_right]
      rw [he]
      exact mul_mem g.2 (inv_mem (P.splitSliceExp_mem_cartanSubgroup h𝔥 hSplit q.2))⟩, q.2)
  left_inv p := by
    have hz : (⟨P.leviZeroInclusion p.1 * P.splitSliceExp p.2,
        P.mem_leviSlice_of_mem_cartanSubgroup hSplit ⟨_,
          mul_mem ((P.leviZeroInclusion_mem_cartanSubgroup_iff h𝔥 hSplit p.1).mpr p.1.2)
            (P.splitSliceExp_mem_cartanSubgroup h𝔥 hSplit p.2)⟩⟩ : P.leviSlice) =
        P.leviSliceCoordinates (P.leviZeroGroupEquiv p.1, p.2) :=
      Subtype.ext (Subtype.ext rfl)
    simp only [hz, ContinuousMulEquiv.symm_apply_apply]
  right_inv g := by
    apply Subtype.ext
    apply Subtype.ext
    have h := congrArg (fun z : P.leviSlice => ((z : R.zeroGroup) : G))
      (P.leviSliceCoordinates.apply_symm_apply
        ⟨g, P.mem_leviSlice_of_mem_cartanSubgroup hSplit g⟩)
    exact h
  map_mul' p q := by
    apply Subtype.ext
    have h := map_mul P.leviSliceCoordinates (P.leviZeroGroupEquiv p.1.1, p.2)
      (P.leviZeroGroupEquiv q.1.1, q.2)
    rw [Prod.mk_mul_mk, ← map_mul P.leviZeroGroupEquiv] at h
    have h' := congrArg (fun z : P.leviSlice => (z : R.zeroGroup)) h
    exact h'
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    exact (P.continuous_leviZeroInclusion.comp (continuous_subtype_val.comp continuous_fst)).mul
      (P.continuous_splitSliceExp.comp continuous_snd)
  continuous_invFun := by
    have hq : Continuous fun g : R.cartanSubgroup 𝔥 => P.leviSliceCoordinates.symm
        ⟨g, P.mem_leviSlice_of_mem_cartanSubgroup hSplit g⟩ :=
      P.leviSliceCoordinates.symm.continuous.comp (continuous_subtype_val.subtype_mk _)
    exact ((P.leviZeroGroupEquiv.symm.continuous.comp (continuous_fst.comp hq)).subtype_mk _).prodMk
      (continuous_snd.comp hq)

@[simp] theorem coe_cartanLeviSplitEquiv_apply
    (p : P.leviGroup.cartanSubgroup (P.leviCartan 𝔥) × P.splitPartSlice) :
    ((P.cartanLeviSplitEquiv h𝔥 hSplit p : R.cartanSubgroup 𝔥) : R.zeroGroup) =
      P.leviZeroInclusion p.1 * P.splitSliceExp p.2 :=
  rfl

/-- The map `(T m, (n, k)) ↦ H m n k` from `T\⁰L × (N × K)` to `H\⁰G`. -/
def cartanLeviQuotientMap :
    LeftQuotient (P.leviGroup.cartanSubgroup (P.leviCartan 𝔥)) ×
      (P.nilradicalSubgroup × R.maximalCompact) → LeftQuotient (R.cartanSubgroup 𝔥) :=
  quotientSubgroupProductMap (R.cartanSubgroup 𝔥) (P.leviGroup.cartanSubgroup (P.leviCartan 𝔥))
    P.leviZeroInclusion
    (fun s => (P.leviZeroInclusion_mem_cartanSubgroup_iff h𝔥 hSplit s).mpr s.2)
    P.nilradicalCompactMul

@[simp] theorem cartanLeviQuotientMap_mk (m : P.leviGroup.zeroGroup)
    (x : P.nilradicalSubgroup × R.maximalCompact) :
    P.cartanLeviQuotientMap h𝔥 hSplit
        (leftQuotientMap (P.leviGroup.cartanSubgroup (P.leviCartan 𝔥)) m, x) =
      leftQuotientMap (R.cartanSubgroup 𝔥) (P.leviZeroInclusion m * P.nilradicalCompactMul x) :=
  rfl

theorem continuous_cartanLeviQuotientMap : Continuous (P.cartanLeviQuotientMap h𝔥 hSplit) :=
  continuous_quotientSubgroupProductMap _ _ _ _ _ P.continuous_leviZeroInclusion
    P.continuous_nilradicalCompactMul

/-- **The quotient measure on `H\⁰G` in Levi, nilradical and compact coordinates.** For a
θ-stable Cartan subgroup `H = T A₀` whose split part is the split component of `P`, every
measure `ν` on `H\⁰G` compatible with Haar measures on `⁰G` and `H` is a positive finite
multiple of the image of `νL ⊗ dn ⊗ dk` under `(T m, (n, k)) ↦ H m n k`, for every measure
`νL` on `T\⁰L` compatible with Haar measures on `⁰L` and `T`, every Haar measure `dn` on `N`
and the probability Haar measure `dk` on `K`. -/
theorem exists_eq_smul_map_cartanLeviQuotientMap
    (μ : Measure R.zeroGroup) [μ.IsHaarMeasure]
    (μH : Measure (R.cartanSubgroup 𝔥)) [μH.IsHaarMeasure] [IsMulRightInvariant μH]
    (ν : Measure (LeftQuotient (R.cartanSubgroup 𝔥)))
    (hν : IsCompatible (R.cartanSubgroup 𝔥) μ μH ν)
    (μL : Measure P.leviGroup.zeroGroup) [μL.IsHaarMeasure]
    (μT : Measure (P.leviGroup.cartanSubgroup (P.leviCartan 𝔥))) [μT.IsHaarMeasure]
    [IsMulRightInvariant μT]
    (νL : Measure (LeftQuotient (P.leviGroup.cartanSubgroup (P.leviCartan 𝔥))))
    (hνL : IsCompatible (P.leviGroup.cartanSubgroup (P.leviCartan 𝔥)) μL μT νL)
    [MeasurableSpace P.nilradicalSubgroup] [BorelSpace P.nilradicalSubgroup]
    (μN : Measure P.nilradicalSubgroup) [μN.IsHaarMeasure] :
    ∃ C : ℝ≥0∞, C ≠ 0 ∧ C ≠ ∞ ∧
      ν = C • (νL.prod (μN.prod R.maximalCompactHaar)).map
        (P.cartanLeviQuotientMap h𝔥 hSplit) := by
  let L := P.leviGroup
  let H := R.cartanSubgroup 𝔥
  let T := L.cartanSubgroup (P.leviCartan 𝔥)
  have : T2Space G := R.t2Space
  have : T2Space P.leviSubgroup := L.t2Space
  have := R.locallyCompactSpace_zeroGroup
  have := R.secondCountableTopology_zeroGroup
  have := R.secondCountableTopology
  have := L.locallyCompactSpace_zeroGroup
  have := L.secondCountableTopology_zeroGroup
  have := P.locallyCompactSpace_splitPartSlice
  have := P.secondCountableTopology_splitPartSlice
  let : MeasurableSpace P.splitPartSlice := borel _
  have : BorelSpace P.splitPartSlice := ⟨rfl⟩
  let : MeasurableSpace P.zeroLeviSubgroup := borel _
  have : BorelSpace P.zeroLeviSubgroup := ⟨rfl⟩
  have : SecondCountableTopology P.nilradicalSubgroup :=
    TopologicalSpace.Subtype.secondCountableTopology (P.nilradicalSubgroup : Set G)
  have : LocallyCompactSpace P.nilradicalSubgroup :=
    P.nilradicalExpHomeomorph.locallyCompactSpace_iff.mp inferInstance
  have : SecondCountableTopology R.maximalCompact :=
    TopologicalSpace.Subtype.secondCountableTopology (R.maximalCompact : Set G)
  have hH : IsClosed (H : Set R.zeroGroup) := R.isClosed_cartanSubgroup 𝔥
  have hT : IsClosed (T : Set L.zeroGroup) := L.isClosed_cartanSubgroup _
  have : LocallyCompactSpace H := hH.locallyCompactSpace
  have : LocallyCompactSpace T := hT.locallyCompactSpace
  have : SecondCountableTopology H :=
    TopologicalSpace.Subtype.secondCountableTopology (H : Set R.zeroGroup)
  have : SecondCountableTopology T :=
    TopologicalSpace.Subtype.secondCountableTopology (T : Set L.zeroGroup)
  let μA : Measure P.splitPartSlice := Measure.haar
  let κ := R.maximalCompactHaar
  -- The Haar measure of `H` in the coordinates `T × A₀`.
  let e := P.cartanLeviSplitEquiv h𝔥 hSplit
  have : IsHaarMeasure ((μT.prod μA).map e) := e.isHaarMeasure_map _
  have hJY : (μT.prod μA).map e =
      ((haarScalarFactor ((μT.prod μA).map e) μH : ℝ≥0) : ℝ≥0∞) • μH := by
    rw [← ENNReal.smul_def]
    exact isMulLeftInvariant_eq_smul _ _
  have hc' : ((haarScalarFactor ((μT.prod μA).map e) μH : ℝ≥0) : ℝ≥0∞) ≠ 0 :=
    ENNReal.coe_ne_zero.mpr (haarScalarFactor_pos_of_isHaarMeasure _ _).ne'
  -- The Haar measure of `⁰G` in the coordinates `⁰L × A₀ × N × K`.
  let μLsl := P.leviSliceProductMeasure (μL.map P.leviZeroSliceEquiv) μA
  have : IsHaarMeasure (μL.map P.leviZeroSliceEquiv) := P.leviZeroSliceEquiv.isHaarMeasure_map μL
  have : IsHaarMeasure μLsl := P.isHaarMeasure_leviSliceProductMeasure _ _
  obtain ⟨c₀, hc₀, hμ, -⟩ := P.exists_pos_eq_smul_map_inducingSliceCompactMul μ μLsl μN
  have mp1 : MeasurePreserving
      (fun q : L.zeroGroup × P.splitPartSlice =>
        P.leviSliceCoordinates (P.zeroLeviZeroGroupEquiv (P.leviZeroSliceEquiv q.1), q.2))
      (μL.prod μA) μLsl :=
    (P.measurePreserving_leviSliceCoordinates (μL.map P.leviZeroSliceEquiv) μA).comp
      ((P.leviZeroSliceEquiv.continuous.measurable.measurePreserving μL).prod
        (MeasurePreserving.id μA))
  have mp2 := (mp1.prod (MeasurePreserving.id μN)).prod (MeasurePreserving.id κ)
  have mp3 := (measurePreserving_prodAssoc (μL.prod μA) μN κ).symm.comp
    (measurePreserving_prodAssoc μL μA (μN.prod κ)).symm
  have mp := mp2.comp mp3
  have hφ : (fun p : L.zeroGroup × (P.splitPartSlice × (P.nilradicalSubgroup × R.maximalCompact)) =>
      P.leviZeroInclusion p.1 * P.splitSliceExp p.2.1 * P.nilradicalCompactMul p.2.2) =
      P.inducingSliceCompactMul ∘ (Prod.map (Prod.map (fun q : L.zeroGroup × P.splitPartSlice =>
        P.leviSliceCoordinates (P.zeroLeviZeroGroupEquiv (P.leviZeroSliceEquiv q.1), q.2)) id) id ∘
        (MeasurableEquiv.prodAssoc.symm ∘ MeasurableEquiv.prodAssoc.symm)) := by
    funext p
    apply Subtype.ext
    rw [Subgroup.coe_mul, Subgroup.coe_mul, coe_nilradicalCompactMul]
    exact (mul_assoc _ _ _).symm
  have hmap : (μL.prod (μA.prod (μN.prod κ))).map
      (fun p : L.zeroGroup × (P.splitPartSlice × (P.nilradicalSubgroup × R.maximalCompact)) =>
        P.leviZeroInclusion p.1 * P.splitSliceExp p.2.1 * P.nilradicalCompactMul p.2.2) =
      ((c₀ : ℝ≥0∞))⁻¹ • μ := by
    rw [hφ, ← Measure.map_map P.continuous_inducingSliceCompactMul.measurable mp.measurable,
      mp.map_eq, hμ, ENNReal.smul_def, smul_smul,
      ENNReal.inv_mul_cancel (ENNReal.coe_ne_zero.mpr hc₀.ne') ENNReal.coe_ne_top, one_smul]
  obtain ⟨r, -, hr, -⟩ := exists_continuous_isNormalizingFunction H hH μH
  have key := IsCompatible.map_quotientSubgroupProduct H T P.leviZeroInclusion
    (fun s => (P.leviZeroInclusion_mem_cartanSubgroup_iff h𝔥 hSplit s).mpr s.2)
    P.nilradicalCompactMul hH hT P.continuous_leviZeroInclusion P.continuous_nilradicalCompactMul
    P.splitSliceExp P.continuous_splitSliceExp (P.splitSliceExp_mem_cartanSubgroup h𝔥 hSplit)
    (fun m y => Subtype.ext ((P.commute_splitPartExp (m : P.leviSubgroup)
      y.val.toAdd).map P.leviSubgroup.subtype).eq)
    hν hνL μA (μN.prod κ) ((c₀ : ℝ≥0∞))⁻¹ _ hJY hmap _ hr
  refine ⟨(c₀ : ℝ≥0∞) * (haarScalarFactor ((μT.prod μA).map e) μH : ℝ≥0),
    mul_ne_zero (ENNReal.coe_ne_zero.mpr hc₀.ne') hc',
    ENNReal.mul_ne_top ENNReal.coe_ne_top ENNReal.coe_ne_top, ?_⟩
  rw [mul_smul]
  change ν = (c₀ : ℝ≥0∞) • (haarScalarFactor ((μT.prod μA).map e) μH : ℝ≥0∞) •
    (νL.prod (μN.prod κ)).map (P.cartanLeviQuotientMap h𝔥 hSplit)
  rw [show P.cartanLeviQuotientMap h𝔥 hSplit = quotientSubgroupProductMap H T P.leviZeroInclusion
    (fun s => (P.leviZeroInclusion_mem_cartanSubgroup_iff h𝔥 hSplit s).mpr s.2)
    P.nilradicalCompactMul from rfl, key, smul_smul,
    ENNReal.mul_inv_cancel (ENNReal.coe_ne_zero.mpr hc₀.ne') ENNReal.coe_ne_top, one_smul]

end Langlands.RealReductive.ParabolicPair
