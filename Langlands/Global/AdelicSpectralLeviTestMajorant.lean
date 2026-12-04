import Langlands.Global.AdelicSpectralIntegralLeviTest
import Langlands.Global.AdelicLeviCuspTestBounds
import Langlands.Automorphic.GroupSchemeSliceAdelicGrowthReduction
import Langlands.Global.EisensteinConstantTerm.Points

/-! # A joint majorant for the spectral Levi test -/

noncomputable section

open CategoryTheory AlgebraicGeometry Filter MeasureTheory Set
open scoped CategoryTheory.MonObj

set_option autoImplicit false

namespace Langlands.Global.StandardParabolicFamily

open GroupScheme AdelicGroupPoints Automorphic.GroupSchemeFunctions RepresentationGrowth

universe u

variable {F : Type u} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  (fam : StandardParabolicFamily F G) (J : StandardIndex F G fam.i fam.ν)
  {N : ℕ} (rho : MatrixRepresentation G (Fin N))

local notation "A" => AdelicGroupPoints F G
local notation "U" => SubgroupFunctor.range (fam.iU J ≫ fam.p J)
local notation "AU" => AdelicSubgroupPoints.adelicPoints F G U
local notation "ΓU" => AdelicSubgroupPoints.rationalSubgroup F G U
local notation "DU" => LeftCosetSpace.fundamentalDomain ΓU
  (AdelicSubgroupPoints.isDiscrete_rationalSubgroup F G U)
local notation "νU" => Measure.restrict (AdelicSubgroupPoints.normalizedHaarMeasure F G U) DU
local notation "M" => fam.M J
local notation "M₁" => normOneSubgroup F M
local notation "ΓM" => rationalNormOneSubgroup F M
local notation "DM" => LeftCosetSpace.fundamentalDomain ΓM (isDiscrete_rationalNormOneSubgroup F M)
local notation "νM" => Measure.restrict (Measure.haar : Measure M₁) DM
local notation "j" => fam.l J ≫ fam.p J
local notation "leviMap" => map F M G j
local notation "H" => adelicHeight F G rho

local instance spectralLeviTestRadicalClosed : IsClosed (AU : Set A) :=
  AdelicSubgroupPoints.isClosed_adelicPoints_range F G (fam.iU J ≫ fam.p J)
attribute [local instance] LeftCosetSpace.secondCountableTopology_subgroup

/-- The radical and norm-one Levi fundamental domains have finite measure
for their corresponding Haar measures. -/
theorem finiteMeasure_radicalLeviFundamentalDomains :
    IsFiniteMeasure νU ∧ IsFiniteMeasure νM := by
  let := fam.compactSpace_radicalRationalQuotient J
  let dU := AdelicSubgroupPoints.normalizedHaarMeasure F G U
  let dQU := AdelicSubgroupPoints.normalizedRationalQuotientHaarMeasure F G U
  let : IsProbabilityMeasure dQU :=
    AdelicSubgroupPoints.normalizedRationalQuotientHaarMeasure_isProbabilityMeasure F G U
  let dQM := normOneRationalQuotientHaarMeasure F M
  let : IsFiniteMeasure dQM :=
    connectedReductiveFiniteVolume F M (fam.isCompatible J).levi.isConnectedReductive
  constructor
  · refine ⟨?_⟩
    change (dU.restrict DU) univ < ⊤
    rw [Measure.restrict_apply_univ, ← LeftCosetSpace.quotientMeasure_univ ΓU dU DU,
      ← EisensteinConstantTerm.normalizedRationalQuotientHaarMeasure_eq_quotientMeasure U]
    exact measure_lt_top dQU univ
  · refine ⟨?_⟩
    rw [Measure.restrict_apply_univ, ← LeftCosetSpace.quotientMeasure_univ ΓM Measure.haar DM]
    exact measure_lt_top dQM univ

set_option maxHeartbeats 850000 in
/-- After choosing a representative of a norm-one Levi class, the
adelic radical point may be replaced by a point of one compact set.
The product changes by left translation by a rational point of the
parabolic, independently of the right argument. -/
theorem exists_compactRadicalRepresentatives_after_Levi :
    ∃ C : Set AU, IsCompact C ∧
      ∀ (u : AU) (m m' : M₁), LeftCosetSpace.mk ΓM m' = LeftCosetSpace.mk ΓM m →
        ∃ (rM : RationalGroupPoints F M) (u' : AU) (r : A),
          m' = rationalNormOne F M rM * m ∧ u' ∈ C ∧ r ∈ rationalImage F (fam.p J) ∧
            ∀ g, u'.val * (leviMap m'.val * g) = r * (u.val * (leviMap m.val * g)) := by
  let hU := (fam.isUnipotentRadical J).1
  obtain ⟨C, hC, hrep⟩ := AdelicSubgroupPoints.exists_isCompact_rational_mul_mem_range F
    (fam.iU J ≫ fam.p J) hU.smooth hU.connectedSpace hU.isUnipotent
  let P := SubgroupFunctor.range (fam.p J)
  have hUP : SubgroupFunctor.IsNormalizedBy U P := by
    intro X y x hy hx
    change y ∈ (SubgroupFunctor.range (fam.p J)).carrier X at hy
    change x ∈ (SubgroupFunctor.range (fam.iU J ≫ fam.p J)).carrier X at hx
    rw [(fam.isCompatible J).parabolic_eq] at hy
    rw [fam.range_radical_eq_standardUnipotent J] at hx ⊢
    exact StandardLeviIntersection.conj_mem_standardUnipotent fam.i fam.ν hy hx
  refine ⟨C, hC, fun u m m' hm => ?_⟩
  have hrel : m' * m⁻¹ ∈ ΓM := (LeftCosetSpace.mk_eq_mk_iff ΓM m m').mp hm.symm
  obtain ⟨rM, hrel⟩ := hrel
  have hm' : m' = rationalNormOne F M rM * m := by rw [hrel, inv_mul_cancel_right]
  let r := leviMap (rational F M rM)
  have hr : r ∈ AdelicSubgroupPoints.adelicPoints F G P := by
    refine SubgroupFunctor.mem_range.mpr ⟨map F M (fam.P J) (fam.l J) (rational F M rM), ?_⟩
    change map F (fam.P J) G (fam.p J)
      (map F M (fam.P J) (fam.l J) (rational F M rM)) = r
    dsimp only [r]
    rw [map_comp_apply_of_hom]
  let v := AdelicSubgroupPoints.adelicNormalizerConj F G hUP ⟨r, hr⟩ u
  obtain ⟨a, ha, hav⟩ := hrep v
  have hM : leviMap m'.val = r * leviMap m.val := by
    rw [hm']
    exact map_mul (map F M G j) (rational F M rM) m.val
  refine ⟨rM, a * v, a.val * r, hm', hav, ?_, fun g => ?_⟩
  · exact (rationalImage F (fam.p J)).mul_mem
      (rationalImage_comp_le (fam.iU J) (fam.p J) ((mem_rationalSubgroup_range_iff _ a).mp ha))
      (rationalImage_comp_le (fam.l J) (fam.p J) ⟨rM, rfl⟩)
  · rw [hM]
    simp only [Subgroup.coe_mul, v, AdelicSubgroupPoints.adelicNormalizerConj_coe]
    group

/-- A common moderate height bound for the spectral family and a weighted
representative bound for the Levi test give joint integrability. When a
Levi representative changes, the radical variable is conjugated before
choosing a compact radical representative. -/
theorem integrable_constantTermLeviTestKernel_of_weighted
    {X : Type*} [MeasurableSpace X] (dτ : Measure X) [SFinite dτ]
    (hN : 0 < N)
    (E : X → ContinuousRationalFunctions F G) (c : X → ℂ) (hc : Integrable c dτ)
    (hE : Measurable fun p : X × A => evaluate F G (E p.1) p.2)
    (ψ : AdelicGroupPoints F M → ℂ) (hψ : Measurable ψ)
    (hψinv : IsLeftInvariantUnder F M (rationalSubgroup F M) ψ)
    (hψweight : fam.HasWeightedLeviTestBound J rho ψ) (g : A)
    {B d : ℝ} (hB : 0 ≤ B) (hd : 0 ≤ d)
    (hBound : ∀ t y, ‖evaluate F G (E t) y‖ ≤ B * H y ^ d) :
    Integrable (fam.constantTermLeviTestKernel J E c g ψ) (Measure.prod νM (Measure.prod νU dτ)) := by
  let : IsFiniteMeasure νU := (fam.finiteMeasure_radicalLeviFundamentalDomains J).1
  let : IsFiniteMeasure νM := (fam.finiteMeasure_radicalLeviFundamentalDomains J).2
  obtain ⟨K, hK, hKrep⟩ := fam.exists_compactRadicalRepresentatives_after_Levi J
  obtain ⟨D, hD, hrep⟩ := hψweight d hd
  obtain ⟨R, hR⟩ := (hK.image ((continuous_adelicHeight F G rho hN).comp continuous_subtype_val)).bddAbove
  let L : ℝ := max R 1 * H g
  let C : ℝ := B * L ^ d * D
  have hpos (z : A) : 0 ≤ H z := zero_le_one.trans (one_le_adelicHeight F G rho hN z)
  have hL : 0 ≤ L := mul_nonneg (zero_le_one.trans (le_max_right _ _)) (hpos _)
  have hC : 0 ≤ C := mul_nonneg (mul_nonneg hB (Real.rpow_nonneg hL _)) hD
  have hweight (u : AU) (m : M₁) (t : X) :
      ‖evaluate F G (E t) (u.val * (leviMap m.val * g))‖ * ‖ψ m.val‖ ≤ C := by
    obtain ⟨m', hm', hm'bound⟩ := hrep (LeftCosetSpace.mk ΓM m)
    obtain ⟨rM, u', r, hmRel, huK, hr, heq⟩ := hKrep u m m' hm'
    have hu' : H u'.val ≤ max R 1 :=
      (hR ⟨u', huK, rfl⟩).trans (le_max_left _ _)
    have hψm : ψ m'.val = ψ m.val := by
      rw [hmRel]
      exact hψinv _ ⟨rM, rfl⟩ m.val
    have he : evaluate F G (E t) (u'.val * (leviMap m'.val * g)) =
        evaluate F G (E t) (u.val * (leviMap m.val * g)) := by
      obtain ⟨q, rfl⟩ := rationalImage_le_rationalSubgroup (fam.p J) hr
      rw [heq, evaluate_rational_mul F G]
    have hHeight : H (u'.val * (leviMap m'.val * g)) ≤ L * H (leviMap m'.val) := by
      have h₁ := adelicHeight_mul_le F G rho hN u'.val (leviMap m'.val * g)
      have h₂ := adelicHeight_mul_le F G rho hN (leviMap m'.val) g
      refine h₁.trans ((mul_le_mul hu' h₂ (hpos _) (zero_le_one.trans (le_max_right _ _))).trans_eq ?_)
      unfold L
      ring
    rw [← he, ← hψm]
    calc
      _ ≤ (B * H (u'.val * (leviMap m'.val * g)) ^ d) * ‖ψ m'.val‖ :=
        mul_le_mul_of_nonneg_right (hBound t _) (norm_nonneg _)
      _ ≤ (B * (L * H (leviMap m'.val)) ^ d) * ‖ψ m'.val‖ :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (hpos _) hHeight hd) hB) (norm_nonneg _)
      _ = (B * L ^ d) * (H (leviMap m'.val) ^ d * ‖ψ m'.val‖) := by
        rw [Real.mul_rpow hL (hpos _)]
        ring
      _ ≤ C := mul_le_mul_of_nonneg_left hm'bound (mul_nonneg hB (Real.rpow_nonneg hL _))
  have hc' : Integrable (fun x : M₁ × AU × X => c x.2.2) (Measure.prod νM (Measure.prod νU dτ)) :=
    (hc.comp_snd νU).comp_snd νM
  have harg : Measurable fun x : M₁ × AU × X => x.2.1.val * (leviMap x.1.val * g) :=
    (measurable_subtype_coe.comp measurable_snd.fst).mul
      (((leviMap).continuous.measurable.comp (measurable_subtype_coe.comp measurable_fst)).mul_const g)
  have hEm := hE.comp (measurable_snd.snd.prodMk harg)
  refine (hc'.norm.mul_const C).mono' ?_ (Eventually.of_forall fun x => ?_)
  · exact (hc'.aestronglyMeasurable.mul hEm.aestronglyMeasurable).mul
      (Complex.continuous_conj.measurable.comp (hψ.comp (measurable_subtype_coe.comp measurable_fst))).aestronglyMeasurable
  · simp only [constantTermLeviTestKernel, norm_mul, Complex.norm_conj, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hweight x.2.1 x.1 x.2.2) (norm_nonneg _)

end Langlands.Global.StandardParabolicFamily
