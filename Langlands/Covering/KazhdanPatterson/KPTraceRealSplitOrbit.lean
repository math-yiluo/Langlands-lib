import Langlands.Covering.KazhdanPatterson.KPTraceParabolicChart
import Langlands.Covering.KazhdanPatterson.KPTraceSplitDisplacement

/-! # Real orbital integrals in unipotent coordinates -/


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

variable {n : ℕ} (B : BlockShape n)
local notation "G" => GeneralLinear n ℝ
local notation "K" => (unitaryCompact ℝ n)
local notation "M" => B.Levi ℝ
local notation "U" => B.unipotentRadical ℝ
local notation "A[" d "]" => twistedCentralizer (MonoidHom.id M) d
local notation "H[" d "]" => glCentralizer (B.leviEmbedding ℝ d)
local notation "O" => Matrix.unitaryGroup (Fin n) ℝ

/-- The conjugate represented by parabolic coordinates with compact factor one. -/
def realParabolicOrbit (d : M) (hd : IsRegularSemisimple (B.leviEmbedding ℝ d))
    (p : LeftQuotient A[d] × U) : G :=
  twistedOrbitFunction (MonoidHom.id G) (B.leviEmbedding ℝ d) id
    (realParabolicOrbitChart B d hd (p,1))

theorem realParabolicOrbit_mk (d : M) (hd : IsRegularSemisimple (B.leviEmbedding ℝ d))
    (a : M) (v : U) :
    realParabolicOrbit B d hd (leftQuotientMap A[d] a,v) =
      v.val.val⁻¹ * B.leviEmbedding ℝ (a⁻¹ * d * a) * v.val.val := by
  let i := B.leviEmbedding ℝ
  change (i a * (v.val.val * (1 : G)))⁻¹ * i d * (i a * (v.val.val * (1 : G))) =
    v.val.val⁻¹ * i (a⁻¹ * d * a) * v.val.val
  rw [map_mul, map_mul, map_inv]
  group

private theorem continuous_orbit (x : G) {Y : Type} [TopologicalSpace Y] {f : G → Y}
    (hf : Continuous f) : Continuous (twistedOrbitFunction (MonoidHom.id G) x f) := by
  apply (leftQuotient_isOpenQuotientMap (glCentralizer x)).isQuotientMap.continuous_iff.mpr
  change Continuous (fun y : G => f (y⁻¹ * x * y))
  fun_prop

theorem continuous_realParabolicOrbit (d : M) (hd : IsRegularSemisimple (B.leviEmbedding ℝ d)) :
    Continuous (realParabolicOrbit B d hd) :=
  (continuous_orbit _ continuous_id).comp ((continuous_realParabolicOrbitChart B d hd).comp
    (continuous_id.prodMk continuous_const))

theorem integral_realParabolicOrbit (d : M) (hd : IsRegularSemisimple (B.leviEmbedding ℝ d))
    (ν : Measure (LeftQuotient H[d])) [ν.Regular] (hn : ν ≠ 0)
    (hi : ∀ g, MeasurePreserving (rightTranslate H[d] g) ν ν)
    (ρ : Measure (LeftQuotient A[d])) [ρ.Regular] (hr : ρ ≠ 0)
    (hj : ∀ a, MeasurePreserving (rightTranslate A[d] a) ρ ρ)
    (η : Measure U) [η.IsHaarMeasure] :
    ∃ b : ℝ, 0 < b ∧ ∀ F : G → ℂ, Continuous F →
      (∀ (k : O) (x : G), F ((Unitary.toUnits k)⁻¹ * x * Unitary.toUnits k) = F x) →
      orbitalIntegral (B.leviEmbedding ℝ d) ν F =
        b • (∫ p, F (realParabolicOrbit B d hd p) ∂ρ.prod η) := by
  let : LocallyCompactSpace U := B.unipotentRadicalLocallyCompactSpace ℝ
  let : SecondCountableTopology (B.parabolic ℝ) := TopologicalSpace.Subtype.secondCountableTopology _
  let : SecondCountableTopology U := TopologicalSpace.Subtype.secondCountableTopology _
  let : SecondCountableTopology (LeftQuotient A[d]) :=
    (leftQuotient_isOpenQuotientMap A[d]).secondCountableTopology
  let : LocallyCompactSpace (LeftQuotient A[d]) := leftQuotient_locallyCompactSpace A[d]
  let : SecondCountableTopology K := TopologicalSpace.Subtype.secondCountableTopology _
  let κ : Measure K := Measure.haar
  have : κ.IsHaarMeasure := inferInstanceAs Measure.haar.IsHaarMeasure
  obtain ⟨s,hs,he⟩ := measure_realParabolicOrbitChart B d hd ν hn hi ρ hr hj η κ
  refine ⟨s * κ.real Set.univ, mul_pos (by exact_mod_cast hs) measureReal_univ_pos, ?_⟩
  intro F hF hK
  change (∫ q, twistedOrbitFunction (MonoidHom.id G) (B.leviEmbedding ℝ d) F q ∂ν) = _
  rw [he, integral_smul_nnreal_measure, NNReal.smul_def, integral_map
    (continuous_realParabolicOrbitChart B d hd).measurable.aemeasurable
    (continuous_orbit _ hF).aestronglyMeasurable, mul_smul, ← integral_fun_fst]
  congr 1
  apply integral_congr_ae
  filter_upwards with p
  rcases p with ⟨⟨q,v⟩,k⟩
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

open GeneralLinear.BlockShape RealTriangularLift
open GeneralLinear.Iwasawa (diagonalUnits)
local notation "S" => (singletons n)
local notation "N" => (upperUnipotent n ℝ)
local notation "L" => (S).Levi ℝ
local notation "C[" d "]" => twistedCentralizer (MonoidHom.id L) d

private theorem singleton_quotient (d : L) : Subsingleton (LeftQuotient C[d]) := by
  have h (a b : L) : a * b = b * a := by
    funext i
    apply Units.ext
    change ((a i).val * (b i).val : Matrix (Fin 1) (Fin 1) ℝ) = (b i).val * (a i).val
    ext j k
    fin_cases j
    fin_cases k
    simp only [Matrix.mul_apply, Fin.sum_univ_one]
    exact mul_comm _ _
  constructor
  intro x y
  induction x using Quotient.inductionOn with
  | h u =>
    induction y using Quotient.inductionOn with
    | h v =>
      apply Quotient.sound
      change QuotientGroup.rightRel C[d] u v
      rw [QuotientGroup.rightRel_apply]
      change (v * u⁻¹)⁻¹ * d * (v * u⁻¹) = d
      rw [mul_assoc, h d, inv_mul_cancel_left]

theorem integral_realSplitOrbit [MeasurableSpace (upperUnipotent n ℝ)]
    [BorelSpace (upperUnipotent n ℝ)] (a : Fin n → ℝˣ) (ha : Function.Injective a)
    (ν : Measure (LeftQuotient (glCentralizer (diagonalUnits a)))) [ν.Regular] (hn : ν ≠ 0)
    (hi : ∀ g, MeasurePreserving (rightTranslate _ g) ν ν) :
    ∃ b : ℝ, 0 < b ∧ ∀ F : G → ℂ, Continuous F →
      (∀ (k : O) (x : G), F ((Unitary.toUnits k)⁻¹ * x * Unitary.toUnits k) = F x) →
      orbitalIntegral (diagonalUnits a) ν F = b •
        (∫ v : N, F (v.val⁻¹ * diagonalUnits a * v.val) ∂realUnipotentVolume) := by
  have hd := (kp_isRegularSemisimple_diagonalUnits_iff _).mpr ha
  revert ν
  rw [← leviEmbedding_singletonLevi_eq_diagonalUnits] at hd ⊢
  intro ν hν hn hi
  let d := singletonLevi ℝ a
  let : Subsingleton (LeftQuotient C[d]) := singleton_quotient d
  let q := leftQuotientMap C[d] 1
  let ρ := Measure.dirac q
  have hρ : ρ.Regular := by
    let : LocallyCompactSpace (LeftQuotient C[d]) := leftQuotient_locallyCompactSpace C[d]
    let : SecondCountableTopology (LeftQuotient C[d]) :=
      (leftQuotient_isOpenQuotientMap C[d]).secondCountableTopology
    exact Measure.Regular.of_sigmaCompactSpace_of_isLocallyFiniteMeasure ρ
  have hr : ρ ≠ 0 := by simp [ρ]
  have hj (u : L) : MeasurePreserving (rightTranslate C[d] u) ρ ρ := by
    refine ⟨(rightTranslate _ _).measurable, ?_⟩
    rw [show ⇑(rightTranslate C[d] u) = id from funext (fun _ => Subsingleton.elim _ _),
      Measure.map_id]
  let e := upperUnipotentContinuousEquivRadical (n := n) ℝ
  let η := realUnipotentVolume.map e
  have : η.IsHaarMeasure := e.isHaarMeasure_map realUnipotentVolume
  obtain ⟨b,hb,h⟩ := integral_realParabolicOrbit S d hd ν hn hi ρ hr hj η
  refine ⟨b,hb,fun F hF hK => ?_⟩
  have hc := hF.comp (continuous_realParabolicOrbit S d hd)
  have he : Measurable (⇑e) := e.continuous.measurable
  rw [h F hF hK]
  unfold ρ η
  rw [Measure.dirac_prod, integral_map measurable_prodMk_left.aemeasurable
    (by exact hc.aestronglyMeasurable), integral_map he.aemeasurable
      (by exact (hc.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)]
  congr 1
  apply integral_congr_ae
  filter_upwards with v
  unfold q
  rw [realParabolicOrbit_mk, inv_one, one_mul, mul_one]
  rfl

end Langlands.KazhdanPatterson
