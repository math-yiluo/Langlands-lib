import Langlands.Analysis.ProbabilityAveragePairing
import Langlands.Global.AdelicBlockCompactAverageSections
import Langlands.Global.AdelicBlockLeviNormOneProduct
import Langlands.Global.AdelicNormOneCuspidalPairing

/-! # Removing the compact average from a block Levi pairing -/

noncomputable section

open AlgebraicGeometry MeasureTheory NumberField Topology
open scoped CategoryTheory.MonObj ComplexConjugate

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

namespace Langlands.Global.AdelicBlockScalarSections

open Langlands.GeneralLinear Langlands.GroupScheme Langlands.GroupScheme.GeneralLinear
  Langlands.Automorphic.GroupSchemeFunctions
  AdelicGroupPoints GeneralLinearGroupPoints GeneralLinearStandardFamily
  AdelicBlockParabolic AdelicBlockEisensteinGeometry AdelicBlockDeterminantCharacter
  PrimitiveAdelicHeight

variable (F : Type) [Field F] [NumberField F] {n : ℕ} (B : BlockShape n)

local notation "G" => groupScheme (Fin n) (CommRingCat.of F)
local notation "J" => blockIndex F n B
local notation "M" => StandardParabolicFamily.M (family F n) (blockIndex F n B)
local notation "H" => compactIntersection B F
local notation "K" => standardCompactPoints F n
local notation "L" => FullLevi F B
local notation "e" => blockLeviAdelicEquiv F B
local notation "M₁" => normOneSubgroup F M
local notation "Γ" => rationalNormOneSubgroup F M
local notation "Q" => NormOneRationalQuotient F M
local notation "dQ" => normOneRationalQuotientHaarMeasure F M

private local instance (d : ℕ) : IsAffine (groupScheme (Fin d) (CommRingCat.of F)).X.left :=
  isAffine_groupScheme (Fin d) _

private local instance (d : ℕ) :
    LocallyOfFiniteType (groupScheme (Fin d) (CommRingCat.of F)).X.hom :=
  have := (isConnectedReductive_generalLinear F (Fin d)).smooth
  inferInstance

private local instance : SecondCountableTopology K :=
  TopologicalSpace.Subtype.secondCountableTopology (K : Set (AdelicGroupPoints F G))

private local instance : BorelSpace K :=
  inferInstanceAs (BorelSpace (K : Set (AdelicGroupPoints F G)))

local notation "dK" =>
  compactHaarProbability F G K (And.left (standardCompactPoints_isMaximalCompact F n))

private local instance compactPoints_sFinite : SFinite dK := by
  have hK := compactHaarProbability_isProbabilityMeasure F G K
    (standardCompactPoints_isMaximalCompact F n).1
  let : IsFiniteMeasure dK := ⟨hK.measure_univ.trans_lt ENNReal.one_lt_top⟩
  let : SigmaFinite dK := IsFiniteMeasure.toSigmaFinite dK
  infer_instance

private local instance normOneQuotient_sFinite : SFinite dQ := by
  let : IsFiniteMeasure dQ :=
    AdelicSiegelFactors.isFiniteMeasure_normOneRationalQuotientHaarMeasure_of_connectedReductive
      F M ((family F n).isCompatible J).levi.isConnectedReductive
  let : SigmaFinite dQ := IsFiniteMeasure.toSigmaFinite dQ
  infer_instance

/-- Read the standard compact scheme points as adelic matrices. -/
def compactPointsMatrix (k : K) : standardCompact F n :=
  ⟨adelicHomeomorph F n k.val, k.property⟩

/-- Include the compact parabolic intersection into the standard compact scheme points. -/
def compactIntersectionPoints (h : H) : K :=
  ⟨(adelicHomeomorph F n).symm h.val.val, by
    change adelicHomeomorph F n ((adelicHomeomorph F n).symm h.val.val) ∈ standardCompact F n
    rw [ContinuousMulEquiv.apply_symm_apply]
    exact h.property⟩

/-- Project the compact parabolic intersection to the norm-one Levi. -/
def compactIntersectionNormOneLevi (h : H) : M₁ :=
  ⟨(e).symm (B.leviProjection (Adeles F) h.val), by
    apply (mem_normOneSubgroup_iff_blockDeterminantNorm F B _).mpr
    intro i
    rw [ContinuousMulEquiv.apply_symm_apply]
    exact RankinSelberg.LastRowReduction.eq_one_of_isCompact
      (determinantNorm F (B.size i)).toMonoidHom (determinantNorm F (B.size i)).continuous
      (standardCompact F (B.size i)) (isCompact_standardCompact F (B.size i))
      (leviProjection_mem_standardCompact B F h.val h.property i)⟩

local notation "κ" => compactIntersectionPoints F B
local notation "ℓ" => compactIntersectionNormOneLevi F B
local notation "right" => LeftCosetSpace.rightTranslate Γ

private theorem continuous_compactIntersectionPoints : Continuous κ :=
  ((adelicHomeomorph F n).symm.continuous.comp
    (continuous_subtype_val.comp continuous_subtype_val)).subtype_mk _

private theorem continuous_compactIntersectionNormOneLevi : Continuous ℓ :=
  ((e).symm.continuous.comp ((B.leviProjectionContinuous (Adeles F)).continuous.comp
    continuous_subtype_val)).subtype_mk _

private theorem compactPointsMatrix_mul (h : H) (k : K) :
    compactPointsMatrix F (κ h * k) = compactIntersectionInclusion F B h * compactPointsMatrix F k := by
  apply Subtype.ext
  change adelicHomeomorph F n ((adelicHomeomorph F n).symm h.val.val * k.val) =
    h.val.val * adelicHomeomorph F n k.val
  rw [map_mul, ContinuousMulEquiv.apply_symm_apply]

private theorem compactIntersectionNormOneLevi_val (h : H) :
    e (ℓ h).val = B.leviProjection (Adeles F) h.val :=
  (e).apply_symm_apply _

private def compactPairingChange (p : H × (K × Q)) : K × Q :=
  (κ p.1 * p.2.1, right (ℓ p.1)⁻¹ p.2.2)

private theorem measurable_compactPairingChange : Measurable (compactPairingChange F B) := by
  apply Continuous.measurable
  have hK := (continuous_compactIntersectionPoints F B).comp
    (continuous_fst : Continuous (Prod.fst : H × (K × Q) → H))
  have hM := (continuous_compactIntersectionNormOneLevi F B).comp
    (continuous_fst : Continuous (Prod.fst : H × (K × Q) → H))
  exact (hK.mul (continuous_fst.comp continuous_snd)).prodMk
    ((MulOpposite.continuous_op.comp hM.inv).smul (continuous_snd.comp continuous_snd))

private theorem measurePreserving_compactPairingChange (h : H) :
    MeasurePreserving (fun p => compactPairingChange F B (h, p)) ((dK).prod dQ) ((dK).prod dQ) := by
  let hM := ((family F n).isCompatible J).levi.isConnectedReductive
  let : (Measure.haar : Measure M₁).IsMulRightInvariant :=
    normOneHaarRightInvariant F M hM.smooth hM.connectedSpace
  let : MeasurableMul K :=
    ⟨fun k => (continuous_const.mul continuous_id).measurable,
      fun k => (continuous_id.mul continuous_const).measurable⟩
  let : (dK).IsHaarMeasure :=
    compactHaarProbability_isHaarMeasure F G K (standardCompactPoints_isMaximalCompact F n).1
  let : SFinite dK := compactPoints_sFinite F
  let : SFinite dQ := normOneQuotient_sFinite F B
  have hK : MeasurePreserving (fun k : K => κ h * k) dK dK :=
    measurePreserving_mul_left dK (κ h)
  have hQ : MeasurePreserving (right (ℓ h)⁻¹) dQ dQ :=
    measurePreserving_rightTranslate_normOneRationalQuotientHaarMeasure F M (ℓ h)⁻¹
  exact hK.prod hQ

/-- The pairing with an averaged angular test agrees with that of the unaveraged
product against a function with the compact covariance of a parabolic slice. -/
def BlockCompactAveragePairingStatement : Prop :=
  ∀ (a : standardCompact F n → ℂ) (v : L → ℂ)
    (_ : IsLeftInvariantUnder F M (rationalSubgroup F M) (v ∘ e)) (f : K × Q → ℂ)
    (_ : ∀ (h : H) (k : K) (q : Q), f (κ h * k, q) = f (k, right (ℓ h) q)),
    let b (p : K × Q) := a (compactPointsMatrix F p.1) * v (e p.2.out.val)
    let averaged (p : K × Q) :=
      compactAverageSlice F B a v (compactPointsMatrix F p.1) (e p.2.out.val)
    Integrable (fun p => conj (b p) * f p) ((dK).prod dQ) →
      Integrable (fun p => conj (averaged p) * f p) ((dK).prod dQ) ∧
      ∫ p, conj (averaged p) * f p ∂(dK).prod dQ = ∫ p, conj (b p) * f p ∂(dK).prod dQ

theorem blockCompactAveragePairing : BlockCompactAveragePairingStatement F B := by
  intro a v hv f hcov b averaged hInt
  let : SFinite ((dK).prod dQ) :=
    @Measure.prod.instSFinite K Q _ dK (compactPoints_sFinite F) _
      dQ (normOneQuotient_sFinite F B)
  have hInv (p : H × (K × Q)) : f (compactPairingChange F B p) = f p.2 := by
    rcases p with ⟨h, k, q⟩
    change f (κ h * k, right (ℓ h)⁻¹ q) = f (k, q)
    rw [hcov, LeftCosetSpace.rightTranslate_mul, inv_mul_cancel, LeftCosetSpace.rightTranslate_one]
  obtain ⟨hi, he⟩ := @probabilityAveragePairing H (K × Q) _ _
    (compactIntersectionHaar F B) (compactIntersectionHaar_isProbabilityMeasure F B)
    ((dK).prod dQ) ‹SFinite ((dK).prod dQ)›
    (compactPairingChange F B) (measurable_compactPairingChange F B)
    (Filter.Eventually.of_forall (measurePreserving_compactPairingChange F B)) b f
    (Filter.Eventually.of_forall hInv) hInt
  have hAverage (p : K × Q) :
      (∫ h, b (compactPairingChange F B (h, p)) ∂compactIntersectionHaar F B) = averaged p := by
    change (∫ h, a (compactPointsMatrix F (κ h * p.1)) *
      normOneRationalRestriction (v ∘ e) (right (ℓ h)⁻¹ p.2)
      ∂compactIntersectionHaar F B) = _
    unfold averaged compactAverageSlice
    apply integral_congr_ae
    filter_upwards with h
    have hq : right (ℓ h)⁻¹ p.2 = LeftCosetSpace.mk Γ (p.2.out * (ℓ h)⁻¹) :=
      congrArg (right (ℓ h)⁻¹) (Quotient.out_eq p.2).symm
    rw [compactPointsMatrix_mul, hq, normOneRationalRestriction_mk hv]
    simp only [Function.comp_apply, Subgroup.coe_mul, Subgroup.coe_inv, map_mul, map_inv,
      compactIntersectionNormOneLevi_val]
  exact ⟨by simpa only [hAverage] using hi, by simpa only [hAverage] using he⟩

end Langlands.Global.AdelicBlockScalarSections
