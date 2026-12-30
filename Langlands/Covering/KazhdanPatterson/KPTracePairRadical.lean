import Langlands.Covering.KazhdanPatterson.KPTracePairSupport
import Langlands.Covering.KazhdanPatterson.KPTracePairSpin

/-! # Orthogonal changes of variables in the radical -/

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

open scoped CompactlySupported
open KTheory NumberField
attribute [local instance] trivialCoefficientAction realSpinKPTopology realSpinKP_isTopologicalGroup
variable {k : ℕ} [NeZero k] {y : GeneralLinear k ℝ} {v : GeneralLinear 2 ℝ}
local notation "B" => realPairShape k
local notation "G" => GeneralLinear (k+2) ℝ
local notation "Y" => GeneralLinear k ℝ
local notation "V" => GeneralLinear 2 ℝ
local notation "U" => (B).unipotentRadical ℝ
local notation "O" => Matrix.unitaryGroup (Fin (k+2)) ℝ
local notation "P[" x "]" => twistedOrbitFunction (MonoidHom.id _) x id
local notation "W[" x "]" => Real.sqrt ‖weylDiscriminant x‖
local notation "D[" c "]" => realSpinKPModel (k+2) c
local notation "E[" c "]" => (realSpinKPCocycle (k+2) c).Extension
open BaseChange.TwistedLocalDescent GeneralLinear.BlockShape
local notation "δ[" d "]" => archimedeanLeviHalfModulus B d
local notation "K" => unitaryCompact ℝ 2
local notation "I[" a "]" => realPairBlock (1 : Y) a

theorem realPair_orthogonal {a : V} (ha : a ∈ K) : I[a] ∈ unitaryCompact ℝ (k+2) :=
  (Matrix.mem_orthogonalGroup_iff' _ _).mpr (orthogonal_realPairBlock_right
    ((Matrix.mem_orthogonalGroup_iff' _ _).mp ha))

private theorem abs_det_pair {a : V} (ha : a ∈ K) : |a.val.det| = 1 := by
  apply (pow_eq_one_iff_of_nonneg (abs_nonneg _) (by decide : 2 ≠ 0)).mp
  have h := congrArg Matrix.det ((Matrix.mem_orthogonalGroup_iff' _ _).mp ha)
  rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at h
  rw [sq, ← abs_mul, h, abs_one]

theorem realPair_modulus_one {a : V} (ha : a ∈ K) : δ[realPairLevi k (1,a)] = 1 := by
  let l := realPairLevi k (1,a)
  have h (i : Fin (B).length) : |(l i).val.det| = 1 := by
    change Fin 2 at i
    fin_cases i
    · change |(1 : Y).val.det| = 1
      simp
    · exact abs_det_pair ha
  have hi (i : Fin (B).length) : |((l i)⁻¹).val.det| = 1 := by
    have he : |((l i)⁻¹).val.det| * |(l i).val.det| = 1 := by
      rw [← abs_mul, ← Matrix.det_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one,
        Matrix.det_one, abs_one]
    rwa [h, mul_one] at he
  have he : |(lowerAdjoint B l).det| = 1 := by
    rw [det_lowerAdjoint, Finset.abs_prod]
    exact Finset.prod_eq_one fun p _ => by simp only [abs_mul,abs_pow,h,hi,one_pow,one_mul]
  change δ[l] = 1
  rw [archimedeanLeviHalfModulus, Algebra.norm_self, MonoidHom.id_apply, he, inv_one,
    Real.sqrt_one]

theorem realPair_modulus_left {a : V} (ha : a ∈ K) (t : Y) (w : V) :
    δ[realPairLevi k (t,a*w)] = δ[realPairLevi k (t,w)] := by
  rw [show (t,a*w) = ((1,a) : Y × V) * (t,w) by simp, map_mul,
    archimedeanLeviHalfModulus_mul, realPair_modulus_one ha, one_mul]

theorem realPair_modulus_right {a : V} (ha : a ∈ K) (t : Y) (w : V) :
    δ[realPairLevi k (t,w*a)] = δ[realPairLevi k (t,w)] := by
  rw [show (t,w*a) = (t,w) * (1,a) by simp, map_mul,
    archimedeanLeviHalfModulus_mul, realPair_modulus_one ha, mul_one]

/-- Conjugate the radical by the last diagonal block. -/
def realPairRotate (a : V) : MulAut U := (B).leviAction ℝ (realPairLevi k (1,a))

theorem realPairRotate_val (a : V) (n : U) :
    (realPairRotate a n).val.val = I[a] * n.val.val * (I[a])⁻¹ := rfl

theorem continuous_realPairRotate (a : V) : Continuous (realPairRotate (k := k) a) := by
  apply continuous_induced_rng.mpr
  change Continuous (fun n : U => (realPairRotate a n).val)
  apply continuous_induced_rng.mpr
  change Continuous (fun n : U => (realPairRotate a n).val.val)
  simp only [realPairRotate_val]
  have h : Continuous fun n : U => n.val.val :=
    continuous_subtype_val.comp continuous_subtype_val
  exact (continuous_const.mul h).mul continuous_const

theorem integral_realPairRotate (η : Measure U) [η.IsHaarMeasure] {a : V} (ha : a ∈ K)
    (F : U → ℂ) : (∫ n, F (realPairRotate a n) ∂η) = ∫ n, F n ∂η := by
  have hm : MeasurePreserving (realPairRotate a) η η := by
    refine ⟨(continuous_realPairRotate a).measurable,?_⟩
    have h := archimedeanLeviRadicalScaling (F := ℝ) B (realPairLevi k (1,a)) η
    rw [realPair_modulus_one ha,one_pow,inv_one,ENNReal.ofReal_one,one_smul] at h
    exact h
  let e : U ≃ₜ U := {
    toEquiv := (realPairRotate a).toEquiv
    continuous_toFun := continuous_realPairRotate a
    continuous_invFun := by
      have he : (realPairRotate (k := k) a).symm = realPairRotate (k := k) a⁻¹ := by
        change (realPairRotate (k := k) a)⁻¹ = _
        unfold realPairRotate
        rw [← map_inv, ← map_inv, Prod.inv_mk, inv_one]
      change Continuous (realPairRotate (k := k) a).symm
      rw [he]
      exact continuous_realPairRotate _ }
  exact hm.integral_comp e.measurableEmbedding F

theorem realPairRotate_lift (c : ℤ) {a : V} {g : E[c]} (hg : (D[c]).proj g = I[a]) (n : U) :
    (D[c]).radicalLift B (realPairRotate a n) = g * (D[c]).radicalLift B n * g⁻¹ := by
  let : ContractibleSpace U := ((B).radicalCoordinatesHomeomorph ℝ).contractibleSpace
  have hc := (D[c]).continuous_radicalLift B
  refine congrFun ((D[c]).covering.eq_of_comp_eq (hc.comp (continuous_realPairRotate a))
    ((continuous_const.mul hc).mul continuous_const) ?_ 1 ?_) n
  · funext z
    simp only [Function.comp_apply, Pi.mul_apply, map_mul, map_inv, RealSpinCover.proj_radicalLift,
      realPairRotate_val, hg]
  · simp [RealSpinCover.radicalLift_one]

variable (μ : RealOrbitMeasure y) (η : Measure ((realPairShape k).unipotentRadical ℝ))
  [η.IsHaarMeasure]
    {c : ℤ} {f : C_c(GeneralLinear (k+2) ℝ,ℂ)} {u : (realSpinKPCocycle (k+2) c).Extension → ℂ}

theorem RealSpinCover.IsAbelPair.realPairTest_bi (h : (D[c]).IsAbelPair f u)
    (hy : IsRegularSemisimple y) :
    (∀ a : K, ∀ w, realPairTest μ η hy f (a.val*w) = realPairTest μ η hy f w) ∧
    (∀ a : K, ∀ w, realPairTest μ η hy f (w*a.val) = realPairTest μ η hy f w) := by
  constructor
  · intro a w
    simp only [realPairTest_apply,realPairLinear,realPairTransform,pow_one,
      realPair_modulus_left a.property]
    congr 1
    apply integral_congr_ae
    filter_upwards with q
    apply integral_congr_ae
    filter_upwards with n
    rw [← h.1 ⟨I[a.val],realPair_orthogonal a.property⟩ (realPairBlock (P[y] q) w * n.val.val)]
    change _ = f (I[a.val] * _)
    rw [← mul_assoc, ← realPairBlock_mul, one_mul]
  · intro a w
    simp only [realPairTest_apply,realPairLinear,realPairTransform,pow_one,
      realPair_modulus_right a.property]
    congr 1
    apply integral_congr_ae
    filter_upwards with q
    rw [← integral_realPairRotate η a.property (fun n => f (realPairBlock (P[y] q) w * n.val.val))]
    apply integral_congr_ae
    filter_upwards with n
    rw [← h.2.1 ⟨I[a.val],realPair_orthogonal a.property⟩
      (realPairBlock (P[y] q) w * (realPairRotate a.val n).val.val)]
    change _ = f (_ * I[a.val])
    rw [realPairRotate_val, mul_assoc, inv_mul_cancel_right, ← mul_assoc, ← realPairBlock_mul, mul_one]

theorem RealSpinCover.IsAbelPair.realPairSquare_conj (h : (D[c]).IsAbelPair f u)
    (s : ℤˣ) (a : Matrix.unitaryGroup (Fin 2) ℝ) (w : V) :
    realPairSquare μ η c s u ((Unitary.toUnits a)⁻¹ * w * Unitary.toUnits a) =
      realPairSquare μ η c s u w := by
  let b := (Unitary.toUnits a)⁻¹
  have hb : b ∈ K := (K).inv_mem a.property
  obtain ⟨g,hg⟩ := (D[c]).surjective (I[b])
  have ho : g ∈ (D[c]).orthogonal := by
    change (D[c]).proj g ∈ unitaryCompact ℝ (k+2)
    rw [hg]; exact realPair_orthogonal hb
  have he (t : Y) : realSignedSquare c s (realPairBlock t (b*w*b⁻¹)) =
      g * realSignedSquare c s (realPairBlock t w) * g⁻¹ := by
    rw [← realSignedSquare_conj, ← realSpinKPModel_proj, hg, ← realPairBlock_inv,
      ← realPairBlock_mul, ← realPairBlock_mul, inv_one, one_mul, mul_one]
  change realPairSquare μ η c s u (b*w*(Unitary.toUnits a)) = _
  rw [show Unitary.toUnits a = b⁻¹ from (inv_inv _).symm]
  unfold realPairSquare realPairTransform
  rw [conj_pow,realPair_modulus_right ((K).inv_mem hb),realPair_modulus_left hb]
  congr 1
  apply integral_congr_ae
  filter_upwards with q
  rw [← integral_realPairRotate η hb (fun n =>
    u (realSignedSquare c s (realPairBlock (P[y] q) (b*w*b⁻¹)) * (D[c]).radicalLift B n))]
  apply integral_congr_ae
  filter_upwards with n
  rw [he, realPairRotate_lift c hg]
  have hc (r z : E[c]) : g * r * g⁻¹ * (g * z * g⁻¹) = g * ((r*z) * g⁻¹) := by group
  rw [hc,
    (D[c]).radial_orthogonal h.2.2.2.2.1.radial ho, inv_mul_cancel_right]

end Langlands.KazhdanPatterson
