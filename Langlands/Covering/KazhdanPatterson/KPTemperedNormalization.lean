import Langlands.Algebra.CentralSimple.LandherrElementary
import Langlands.Covering.KazhdanPatterson.KPTemperedCorrespondenceStatement
import Langlands.Covering.KazhdanPatterson.CoverQuasicuspidalUnitarization
import Langlands.JacquetLanglands.UnitarizableEssentiallySquareIntegrable
import Langlands.Representation.Classification.ProductLeviCentralCharacter
import Langlands.Representation.Twist.UnitaryModCenterProof
import Langlands.Representation.MatrixCoefficient.SmoothSquareIntegrability

/-! # Unitary central characters and tempered normalization on a finite cover -/

noncomputable section

namespace Langlands.KazhdanPatterson

open GeneralLinear (determinant scalar)
open NormalizedTwoCocycle.Extension (projection projection_surjective)
open MeasureTheory Classification JacquetLanglands
open scoped NNReal

attribute [local instance] trivialCoefficientAction

variable {F : Type} [Field F] {n r : ℕ} [NeZero n]
  {G : CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F)}

/-- A character of the cover unitary on the center is unitary everywhere. -/
theorem kp_norm_eq_one_of_center [CharZero F] (hr : 0 < r)
    (hA : ∀ a : rootsOfUnity n F, a ^ n = 1) (χ : G.Extension →* ℂˣ)
    (hχ : ∀ z : Subgroup.center G.Extension, ‖(χ z : ℂ)‖ = 1) (g : G.Extension) :
    ‖(χ g : ℂ)‖ = 1 := by
  let p := projection G
  let d := determinant (p g)
  let z := scalarPowerLift G n d
  let x := g ^ (n * r) / z
  have hd : determinant (p x) = 1 := by
    change determinant (projection G (g ^ (n * r) / scalarPowerLift G n d)) = 1
    rw [map_div, map_div, determinant_scalarPowerLift, map_pow, map_pow]
    exact div_eq_one.mpr rfl
  have hx : p x ∈ commutator (GeneralLinear r F) :=
    CentralSimple.Landherr.mem_commutator_of_det_eq_one (by norm_num : (2 : F) ≠ 0)
      (p x) (congrArg Units.val hd)
  rw [← map_commutator_of_surjective (projection_surjective G)] at hx
  obtain ⟨y, hy, he⟩ := hx
  have hy' : χ y = 1 := Abelianization.commutator_subset_ker χ hy
  have hk : x / y ∈ (projection G).ker := by
    rw [MonoidHom.mem_ker, map_div, he]
    exact div_eq_one.mpr rfl
  have hx' := hχ ⟨x / y, G.ker_projection_le_center hk⟩
  change ‖(χ (g ^ (n * r) / z / y) : ℂ)‖ = 1 at hx'
  have hz : ‖(χ z : ℂ)‖ = 1 := hχ ⟨z, scalarPowerLift_mem_center G n hA d⟩
  rw [map_div, hy', div_one, map_div, map_pow, Units.val_div_eq_div_val, Units.val_pow_eq_pow_val,
    norm_div, hz, div_one, norm_pow] at hx'
  exact (pow_left_inj₀ (norm_nonneg _) zero_le_one
    (mul_ne_zero (NeZero.ne n) hr.ne')).mp (hx'.trans (one_pow _).symm)

/-- The arbitrary smooth twist in essential square integrability can be removed
when the original central character is unitary. -/
theorem kp_squareIntegrable_of_unitary_center [CharZero F] (hr : 0 < r)
    (hA : ∀ a : rootsOfUnity n F, a ^ n = 1)
    [TopologicalSpace G.Extension] [IsTopologicalGroup G.Extension]
    [MeasurableSpace (G.Extension ⧸ Subgroup.center G.Extension)]
    [BorelSpace (G.Extension ⧸ Subgroup.center G.Extension)]
    (π : SmoothRep.{0,0,0} ℂ G.Extension) [Nontrivial π]
    {ω : Subgroup.center G.Extension →* ℂˣ}
    (hω : HasScalarCharacter π.representation (Subgroup.center G.Extension).subtype ω)
    (hu : ∀ z, ‖(ω z : ℂ)‖ = 1)
    {μ : Measure (G.Extension ⧸ Subgroup.center G.Extension)} [μ.IsHaarMeasure]
    (hπ : π.IsEssentiallySquareIntegrableModuloCenter μ) :
    π.IsSquareIntegrableModuloCenter μ := by
  obtain ⟨χ, ho, c, hc⟩ := hπ
  let c₀ : UnitaryCentralCharacter π.representation :=
    ⟨ω, hω.isOpen_ker continuous_subtype_val π.isSmooth, hu, hω⟩
  have hχ : ∀ g, ‖(χ g : ℂ)‖ = 1 := by
    apply kp_norm_eq_one_of_center hr hA χ
    intro z
    obtain ⟨v, hv⟩ := exists_ne (0 : π)
    have he : (χ z : ℂ) * (ω z : ℂ) = (c.character z : ℂ) := by
      apply smul_left_injective ℂ hv
      dsimp only
      rw [← smul_smul, ← hω z v]
      exact c.acts z v
    simpa only [norm_mul, hu, mul_one, c.norm_eq_one] using congrArg norm he
  refine ⟨c₀, fun ℓ v => ?_⟩
  let e := smoothContragredientTwistEquiv χ π.representation ho
  obtain ⟨ℓ', rfl⟩ := e.surjective ℓ
  rw [← c₀.coefficientNorm_unitaryTwist χ ho hχ, UnitaryCentralCharacter.coefficientNorm_eq _ c]
  exact hc ℓ' v

variable [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]

omit [NeZero n] in
theorem kp_exists_haar_centerQuotient (D : LocalSplitData (projection G)) :
    letI := D.topology
    let Q := G.Extension ⧸ Subgroup.center G.Extension
    letI : MeasurableSpace Q := borel Q
    ∃ μ : Measure Q, μ.IsHaarMeasure := by
  let := D.topology
  let := D.isTopologicalGroup
  let := LocalFieldTopology.generalLinear_t2Space F r
  let := LocalFieldTopology.generalLinear_locallyCompactSpace F r
  let := D.t2Space
  let := D.locallyCompactSpace
  have : IsClosed (Subgroup.center G.Extension : Set G.Extension) := by
    simpa only [Set.centralizer_univ, Subgroup.coe_center] using
      (Set.isClosed_centralizer (Set.univ : Set G.Extension))
  let Q := G.Extension ⧸ Subgroup.center G.Extension
  let : MeasurableSpace Q := borel Q
  let : BorelSpace Q := ⟨rfl⟩
  exact ⟨Measure.haar, inferInstance⟩

/-- The same exponent normalizes the representation for all Haar measures. -/
theorem kp_exists_tempered_twist (hr : 0 < r) (hA : ∀ a : rootsOfUnity n F, a ^ n = 1)
    (D : LocalSplitData (projection G)) {V : Type} [AddCommGroup V] [Module ℂ V] [Nontrivial V]
    (ρ : Representation ℂ G.Extension V) :
    letI := D.topology
    let Q := G.Extension ⧸ Subgroup.center G.Extension
    letI : MeasurableSpace Q := borel Q
    let ν := (determinantNorm F r).comp (projection G)
    (∀ μ : Measure Q, [μ.IsHaarMeasure] → IsEssentiallyTemperedModCenter ν ρ μ) →
      ∃ s : ℝ, ∀ μ : Measure Q, [μ.IsHaarMeasure] → IsTemperedModCenter (realPowerTwist ν (-s) ρ) μ := by
  let := D.topology
  let Q := G.Extension ⧸ Subgroup.center G.Extension
  let : MeasurableSpace Q := borel Q
  let ν := (determinantNorm F r).comp (projection G)
  dsimp only
  intro h
  obtain ⟨μ, hμ⟩ := kp_exists_haar_centerQuotient D
  obtain ⟨d⟩ := h μ
  refine ⟨d.exponent, ?_⟩
  intro μ' hμ'
  obtain ⟨d'⟩ := h μ'
  obtain ⟨c, -⟩ := d.tempered.2
  obtain ⟨c', -⟩ := d'.tempered.2
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  let a := Units.mk0 (LocalField.uniformizer F) (LocalField.uniformizer_ne_zero F)
  let z : Subgroup.center G.Extension := ⟨_, scalarPowerLift_mem_center G n hA a⟩
  have hz : ((ν z : ℝ≥0) : ℝ) ≠ 1 := by
    have he : ν z = determinantNorm F r (uniformizerScalarCenter F r) ^ n := by
      change determinantNorm F r (projection G (scalarPowerLift G n a)) = _
      rw [projection_scalarPowerLift, map_pow, map_pow]
      rfl
    rw [he, Units.val_pow_eq_pow_val, NNReal.coe_pow]
    intro heq
    apply determinantNorm_uniformizerScalarCenter_ne_one (F := F) hr
    exact (pow_left_inj₀ (NNReal.coe_nonneg _) zero_le_one (NeZero.ne n)).mp
      (heq.trans (one_pow _).symm)
  rw [exponent_eq_of_unitaryCentralCharacter ν c c' hv z hz]
  exact d'.tempered

section Linear

variable {V : Type} [AddCommGroup V] [Module ℂ V] [Nontrivial V]
    {ρ : Representation ℂ (GeneralLinear r F) V} {ω : Fˣ →* ℂˣ}

theorem kp_linear_unitary_of_squareIntegrable (hρ : IsSquareIntegrable ρ)
    (hω : HasScalarCharacter ρ scalar ω) (z : Fˣ) : ‖(ω z : ℂ)‖ = 1 := by
  let := centralQuotientMeasurableSpace F r
  have := centralQuotientBorelSpace F r
  obtain ⟨μ, hμ⟩ := exists_isHaarMeasure_centralQuotient F r
  obtain ⟨-, c, -⟩ := hρ μ
  rw [HasScalarCharacter.eq_unitaryCentralCharacter GeneralLinear.scalarToCenter ω hω c z]
  exact c.norm_eq_one _

theorem kp_linear_squareIntegrable_of_unitary (hr : 0 < r)
    (hρ : IsEssentiallySquareIntegrable ρ) (hω : HasScalarCharacter ρ scalar ω)
    (hu : ∀ z, ‖(ω z : ℂ)‖ = 1) : IsSquareIntegrable ρ := by
  have hb : Function.Bijective (GeneralLinear.scalarToCenter (n := r) (R := F)) := by
    constructor
    · intro a b h
      exact (GeneralLinear.scalarEmbedding (R := F) hr).injective (congrArg Subtype.val h)
    · rintro ⟨z, hz⟩
      rw [Matrix.GeneralLinearGroup.center_eq_range_scalar] at hz
      obtain ⟨a, ha⟩ := hz
      exact ⟨a, Subtype.ext ha⟩
  let e := MulEquiv.ofBijective _ hb
  let χ := ω.comp e.symm.toMonoidHom
  have hc : HasScalarCharacter ρ (Subgroup.center _).subtype χ := by
    intro z v
    obtain ⟨a, rfl⟩ := e.surjective z
    change ρ (scalar a) v = (ω (e.symm (e a)) : ℂ) • v
    rw [e.symm_apply_apply]
    exact hω a v
  exact hρ.isSquareIntegrable_of_unitaryCentralCharacter hr
    ⟨χ, hc.isOpen_ker continuous_subtype_val hρ.isAdmissible.1, fun z => hu _, hc⟩

end Linear

end Langlands.KazhdanPatterson
