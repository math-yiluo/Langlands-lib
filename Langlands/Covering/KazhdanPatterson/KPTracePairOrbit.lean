import Langlands.Covering.KazhdanPatterson.KPTracePairQuotient

/-! # Iterated orbital integration in real two-block coordinates -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option Elab.async false
namespace Langlands.KazhdanPatterson
open _root_.Topology GeneralLinear BaseChange TraceFormula QuotientIntegration JacquetLanglands
open Langlands.Archimedean (unitaryCompact)
open Langlands.Global.RankinSelbergGlobal
open _root_.MeasureTheory _root_.MeasureTheory.Measure
open scoped Classical Matrix.Norms.Operator NNReal ENNReal
attribute [local instance high] BaseChange.leftQuotientMeasurableSpace
attribute [local instance] BaseChange.leftQuotient_borelSpace

private local instance glBorel (k : ℕ) : MeasurableSpace (GeneralLinear k ℝ) := borel _
private local instance glBorelSpace (k : ℕ) : BorelSpace (GeneralLinear k ℝ) := ⟨rfl⟩
private local instance glSecondCountable (k : ℕ) : SecondCountableTopology (GeneralLinear k ℝ) :=
  Units.isOpenEmbedding_val.isEmbedding.secondCountableTopology
private local instance glLocallyCompact (k : ℕ) : LocallyCompactSpace (GeneralLinear k ℝ) :=
  Units.isOpenEmbedding_val.locallyCompactSpace

attribute [local instance] realOrbitQuotient_t2 realOrbitQuotient_countable
  realOrbitQuotient_locallyCompact

local notation "Q[" x "]" => LeftQuotient (glCentralizer x)
local notation "P[" x "]" => twistedOrbitFunction (MonoidHom.id _) x id

section General

variable {n : ℕ} (B : BlockShape n)
local notation "G" => GeneralLinear n ℝ
local notation "K" => (unitaryCompact ℝ n)
local notation "M" => B.Levi ℝ
local notation "U" => B.unipotentRadical ℝ
local notation "A[" d "]" => twistedCentralizer (MonoidHom.id M) d
local notation "O" => Matrix.unitaryGroup (Fin n) ℝ

theorem continuous_realOrbitPoint (x : G) : Continuous (P[x]) := by
  apply (leftQuotient_isOpenQuotientMap (glCentralizer x)).isQuotientMap.continuous_iff.mpr
  exact (continuous_inv.mul continuous_const).mul continuous_id

theorem integrable_realParabolicOrbit (d : M) (hd : IsRegularSemisimple (B.leviEmbedding ℝ d))
    (ν : RealOrbitMeasure (B.leviEmbedding ℝ d))
    (ρ : Measure (LeftQuotient A[d])) [ρ.Regular] (hr : ρ ≠ 0)
    (hj : ∀ a, MeasurePreserving (rightTranslate A[d] a) ρ ρ)
    (η : Measure U) [η.IsHaarMeasure] {F : G → ℂ} (hF : Continuous F)
    (hK : ∀ (k : O) (x : G), F ((Unitary.toUnits k)⁻¹ * x * Unitary.toUnits k) = F x)
    (hc : HasCompactSupport (F ∘ P[B.leviEmbedding ℝ d])) :
    Integrable (fun p => F (realParabolicOrbit B d hd p)) (ρ.prod η) := by
  let : LocallyCompactSpace U := B.unipotentRadicalLocallyCompactSpace ℝ
  let : SecondCountableTopology (B.parabolic ℝ) := TopologicalSpace.Subtype.secondCountableTopology _
  let : SecondCountableTopology U := TopologicalSpace.Subtype.secondCountableTopology _
  let : SecondCountableTopology (LeftQuotient A[d]) :=
    (leftQuotient_isOpenQuotientMap A[d]).secondCountableTopology
  let : LocallyCompactSpace (LeftQuotient A[d]) := leftQuotient_locallyCompactSpace A[d]
  let : SecondCountableTopology K := TopologicalSpace.Subtype.secondCountableTopology _
  let κ : Measure K := Measure.haar
  have : κ.IsHaarMeasure := inferInstanceAs Measure.haar.IsHaarMeasure
  obtain ⟨s,hs,he⟩ := measure_realParabolicOrbitChart B d hd ν.μ ν.nonzero ν.invariant ρ hr hj η κ
  let f := F ∘ P[B.leviEmbedding ℝ d]
  have hf : Continuous f := hF.comp (continuous_realOrbitPoint _)
  have hi : Integrable f ν.μ := hf.integrable_of_hasCompactSupport hc
  rw [he] at hi
  have hi' := hi.smul_measure_nnreal (c := s⁻¹)
  rw [smul_smul, inv_mul_cancel₀ hs.ne', one_smul,
      integrable_map_measure hf.aestronglyMeasurable
        (continuous_realParabolicOrbitChart B d hd).measurable.aemeasurable] at hi'
  apply Integrable.of_comp_fst (ν := κ) _ (NeZero.ne _)
  refine hi'.congr (Filter.Eventually.of_forall ?_)
  rintro ⟨⟨q,v⟩,k⟩
  induction q using Quotient.inductionOn with
  | h a =>
    let i := B.leviEmbedding ℝ
    change F ((i a * (v.val.val * k.val))⁻¹ * i d * (i a * (v.val.val * k.val))) =
      F (realParabolicOrbit B d hd (leftQuotientMap A[d] a,v))
    rw [realParabolicOrbit_mk, ← hK (⟨k.val.val,k.property⟩ : O)
      (v.val.val⁻¹ * _ * v.val.val)]
    rw [show Unitary.toUnits (⟨k.val.val,k.property⟩ : O) = k.val from Units.ext rfl,
      map_mul, map_mul, map_inv]
    change _ = F (k.val⁻¹ * (v.val.val⁻¹ * ((i a)⁻¹ * i d * i a) * v.val.val) * k.val)
    congr 1
    group

end General

variable {k : ℕ} [NeZero k] {y : GeneralLinear k ℝ} {v : GeneralLinear 2 ℝ}
local notation "B" => realPairShape k
local notation "G" => GeneralLinear (k+2) ℝ
local notation "Y" => GeneralLinear k ℝ
local notation "V" => GeneralLinear 2 ℝ
local notation "U" => (B).unipotentRadical ℝ
local notation "O" => Matrix.unitaryGroup (Fin (k+2)) ℝ

/-- Average over the first orbit and unipotent conjugation, leaving the
last two-dimensional block as a variable. -/
def realPairAverage (μ : RealOrbitMeasure y) (η : Measure U) (F : G → ℂ) (w : V) : ℂ :=
  ∫ q, ∫ n, F (n.val.val⁻¹ * realPairBlock (P[y] q) w * n.val.val) ∂η ∂μ.μ

theorem integral_realPairAverage (hd : IsRegularSemisimple (realPairBlock y v))
    (ν₀ : RealOrbitMeasure (realPairBlock y v)) (μ : RealOrbitMeasure y) (ν : RealOrbitMeasure v)
    (η : Measure U) [η.IsHaarMeasure] :
    ∃ b : ℝ, 0 < b ∧ ∀ F : G → ℂ, Continuous F →
      (∀ (k : O) (x : G), F ((Unitary.toUnits k)⁻¹ * x * Unitary.toUnits k) = F x) →
      HasCompactSupport (F ∘ P[realPairBlock y v]) →
      orbitalIntegral (realPairBlock y v) ν₀.μ F =
        b • orbitalIntegral v ν.μ (realPairAverage μ η F) := by
  let d := realPairLevi k (y,v)
  let ρ := realPairMeasure μ ν
  have : ρ.Regular := realPairMeasure_regular μ ν
  let : LocallyCompactSpace U := (B).unipotentRadicalLocallyCompactSpace ℝ
  let : SecondCountableTopology ((B).parabolic ℝ) := TopologicalSpace.Subtype.secondCountableTopology _
  let : SecondCountableTopology U := TopologicalSpace.Subtype.secondCountableTopology _
  obtain ⟨b,hb,hI⟩ := integral_realParabolicOrbit B d hd ν₀.μ ν₀.nonzero ν₀.invariant ρ
    (realPairMeasure_ne_zero μ ν) (realPairMeasure_invariant μ ν) η
  refine ⟨b,hb,?_⟩
  intro F hF hK hc
  have hi := integrable_realParabolicOrbit B d hd ν₀ ρ (realPairMeasure_ne_zero μ ν)
    (realPairMeasure_invariant μ ν) η hF hK hc
  refine (hI F hF hK).trans ?_
  congr 1
  let e := (realPairQuotient y v).toMeasurableEquiv
  let T := fun q => ∫ n, F (realParabolicOrbit B d hd (q,n)) ∂η
  have ht : Integrable T ((μ.μ.prod ν.μ).map e) := hi.integral_prod_left
  rw [integral_prod _ hi]
  refine (integral_map_equiv (μ := μ.μ.prod ν.μ) e T).trans ?_
  refine (integral_prod_symm _ ((integrable_map_equiv e T).mp ht)).trans ?_
  apply integral_congr_ae
  filter_upwards with r
  induction r using Quotient.inductionOn with
  | h a =>
    change (∫ q, T (realPairQuotient y v (q,leftQuotientMap _ a)) ∂μ.μ) =
      realPairAverage μ η F (a⁻¹ * v * a)
    apply integral_congr_ae
    filter_upwards with q
    induction q using Quotient.inductionOn with
    | h z =>
      apply integral_congr_ae
      filter_upwards with n
      change F (realParabolicOrbit B d hd (realPairQuotient y v
        (leftQuotientMap _ z,leftQuotientMap _ a),n)) =
        F (n.val.val⁻¹ * realPairBlock (z⁻¹ * y * z) (a⁻¹ * v * a) * n.val.val)
      rw [realPairQuotient_mk,realParabolicOrbit_mk]
      unfold d realPairBlock
      rw [← map_inv, ← map_mul, ← map_mul]
      rfl

end Langlands.KazhdanPatterson
