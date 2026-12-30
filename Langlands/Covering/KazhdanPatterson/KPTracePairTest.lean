import Langlands.Covering.KazhdanPatterson.KPTracePairCover
import Langlands.Covering.KazhdanPatterson.KPTracePairRadical
import Langlands.Covering.KazhdanPatterson.BlockUnipotentLifts

/-! # Descent of a positive spin test to the last two coordinates -/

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
local notation "Q" => LeftQuotient (glCentralizer y)
open Langlands.Covering.CentralCover KPArchRadial
attribute [local instance] realSpinKP_t2Space
local notation "R" => realPairRestriction k
local notation "J[" c "]" => coverPullbackToAmbient (D[c]).proj (R).i
local notation "T[" c "]" => CoverPullback (D[c]).proj (R).i
local notation "C₂[" c "]" => (R).pullback (D[c])
local notation "δ[" d "]" => archimedeanLeviHalfModulus B d
local notation "K" => unitaryCompact ℝ 2

variable (μ : RealOrbitMeasure y) (η : Measure ((realPairShape k).unipotentRadical ℝ))
  (c : ℤ) (s : ℤˣ) (u : (realSpinKPCocycle (k+2) c).Extension → ℂ)

def realPairKernel (t : Y) (e : T[c]) (n : U) : ℂ :=
  u (realSignedSquare c s (realPairBlock t 1) * J[c] e * (D[c]).radicalLift B n)

/-- The cover test obtained by fixing the signed square in the first block. -/
def realPairSpinTest : T[c] → ℂ :=
  realPairDescent μ η 2 (C₂[c]).proj (realPairKernel c s u)

theorem realPair_square_trace_bound {w : V} (ht : w.val.trace ≠ 0) :
    -2 < realTrace (w ^ 2) := by
  have he : (w ^ 2).val.trace = w.val.trace ^ 2 - 2 * w.val.det := by
    simp only [sq, Units.val_mul, Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.det_fin_two]
    ring
  rw [trace_bound_iff, he, sq w, radius_mul, ← sq (radius w), radius, Real.norm_eq_abs,
    Real.sq_sqrt (abs_nonneg _)]
  linarith [le_abs_self w.val.det, sq_pos_of_ne_zero ht]

theorem realPairSquare_eq_principal (polarSec : PolarSection (C₂[c]).proj) (w : V)
    (hd : 0 < w.val.det) (ht : w.val.trace ≠ 0) :
    realPairSquare μ η c (s * realSpinSignTwo w) u w = realPairSpinTest μ η c s u (polarSec.lift (w ^ 2)) := by
  have hw := realPair_square_trace_bound ht
  have hd' : 0 < (w ^ 2).val.det := by
    rw [sq,Units.val_mul,Matrix.det_mul]; exact mul_pos hd hd
  simp only [realPairSquare,realPairTransform,realPairSpinTest,realPairDescent,realPairKernel,
    realSignedSquare_pair_principal c polarSec s _ w hd ht, polarSec.proj _ (mem_polarDomain_of_trace hd' hw)]

variable {c u}

private theorem continuous_pairKernel (hu : Continuous u) :
    Continuous (fun z : (Y × T[c]) × U => realPairKernel c s u z.1.1 z.1.2 z.2) := by
  have hJ : Continuous J[c] := continuous_coverPullbackToAmbient _ _
  exact hu.comp ((((continuous_realSignedSquare c s).comp (continuous_realPairBlock.comp
    ((continuous_fst.comp continuous_fst).prodMk continuous_const))).mul
    (hJ.comp (continuous_snd.comp continuous_fst))).mul
    (((D[c]).continuous_radicalLift B).comp continuous_snd))

private theorem proj_pairSignedSquare (t : Y) :
    (D[c]).proj (realSignedSquare c s (realPairBlock t 1)) = realPairBlock t 1 ^ 2 := by
  rw [realSpinKPModel_proj, projection_realSignedSquare]

private theorem support_pairKernel (t : Y) (e : T[c]) (n : U)
    (h : realPairKernel c s u t e n ≠ 0) :
    realPairBlock (t ^ 2) ((C₂[c]).proj e) * n.val.val ∈ (D[c]).proj '' tsupport u := by
  refine ⟨_,subset_tsupport u h,?_⟩
  rw [map_mul, map_mul, RealSpinCover.proj_radicalLift, RealSpinRestriction.proj_toAmbient,
    realPairRestriction_apply, proj_pairSignedSquare, realPairBlock_pow,
    ← realPairBlock_mul, one_pow, mul_one, one_mul]

variable [η.IsHaarMeasure]

theorem realPairSpinTest_regular (hy : IsRegularSemisimple (y ^ 2)) (hu : Continuous u)
    (hk : HasCompactSupport u) : Continuous (realPairSpinTest μ η c s u) ∧
    HasCompactSupport (realPairSpinTest μ η c s u) := by
  have : FirstCountableTopology T[c] := by
    constructor
    intro x
    obtain ⟨e,hx,_⟩ := (C₂[c]).covering.isLocalHomeomorph x
    have he := e.symm.map_nhds_eq (e.map_source hx)
    rw [e.left_inv hx] at he
    rw [← he]
    infer_instance
  have : WeaklyLocallyCompactSpace T[c] := by
    constructor
    intro x
    obtain ⟨A,hA,ha⟩ := exists_compact_mem_nhds ((C₂[c]).proj x)
    exact ⟨_,(C₂[c]).proper_proj.isCompact_preimage hA,
      (C₂[c]).continuous_proj.continuousAt.preimage_mem_nhds ha⟩
  have hK := hk.isCompact.image (D[c]).continuous_proj
  exact ⟨continuous_realPairDescent μ η hy (C₂[c]).continuous_proj
    (continuous_pairKernel s hu) hK (support_pairKernel s),
    hasCompactSupport_realPairDescent μ η hy (C₂[c]).proper_proj hK (support_pairKernel s)⟩

private theorem integrable_pairKernel (hy : IsRegularSemisimple (y ^ 2)) (hu : Continuous u)
    (hk : HasCompactSupport u) (e : T[c]) :
    Integrable (fun z : Q × U => realPairKernel c s u (P[y] z.1) e z.2) (μ.μ.prod η) := by
  let : LocallyCompactSpace U := (B).unipotentRadicalLocallyCompactSpace ℝ
  let : SecondCountableTopology ((B).parabolic ℝ) := TopologicalSpace.Subtype.secondCountableTopology _
  let : SecondCountableTopology U := TopologicalSpace.Subtype.secondCountableTopology _
  have he : Continuous (fun z : Q × U => ((P[y] z.1,e),z.2)) :=
    (((continuous_realOrbitPoint y).comp continuous_fst).prodMk continuous_const).prodMk
      continuous_snd
  have hc := (continuous_pairKernel s hu).comp he
  apply hc.integrable_of_hasCompactSupport
  have hj := (proper_realPairCoordinates hy).isCompact_preimage (hk.isCompact.image (D[c]).continuous_proj)
  apply HasCompactSupport.of_support_subset_isCompact (hj.image
    ((continuous_fst.comp continuous_fst).prodMk continuous_snd))
  rintro ⟨q,n⟩ hn
  exact ⟨((q,(C₂[c]).proj e),n),support_pairKernel s _ _ _ hn,rfl⟩

private theorem realPairSpinTest_spin (hy : IsRegularSemisimple (y ^ 2)) (hu : Continuous u)
    (hk : HasCompactSupport u) (hr : (D[c]).IsPositiveSpinRadial u) :
    HasLeftSpinType (C₂[c]).j (realPairSpinTest μ η c s u) := by
  let : LocallyCompactSpace U := (B).unipotentRadicalLocallyCompactSpace ℝ
  let : SecondCountableTopology ((B).parabolic ℝ) := TopologicalSpace.Subtype.secondCountableTopology _
  let : SecondCountableTopology U := TopologicalSpace.Subtype.secondCountableTopology _
  intro e
  let F := fun (a : RealCliffordSpin 2) (z : Q × U) =>
    realPairKernel c s u (P[y] z.1) ((C₂[c]).j a * e) z.2
  have hi (a) : Integrable (F a) (μ.μ.prod η) := integrable_pairKernel μ η s hy hu hk _
  have hf (z) : IsSpinCoefficient (fun a => F a z) := by
    let t := P[y] z.1
    let h := realSignedSquare c s (realPairBlock t 1)
    have he (a) : F a z = u ((D[c]).j ((R).j a) * (h * J[c] e * (D[c]).radicalLift B z.2)) := by
      change u (h * J[c] ((C₂[c]).j a * e) * _) = _
      rw [map_mul, ← mul_assoc, (realSignedSquare_commute_pair c s t ((C₂[c]).j a)).eq,
        RealSpinRestriction.pullback_j]
      simp only [h,mul_assoc]
    simp_rw [he]
    exact (R).restrict (hr.radial.spin _)
  have hcoef := IsSpinCoefficient.integral hi hf
  let b := W[y ^ 2] * δ[realPairLevi k (y ^ 2, (C₂[c]).proj e)]
  have he (a) : realPairSpinTest μ η c s u ((C₂[c]).j a * e) =
      b • (∫ z, F a z ∂μ.μ.prod η) := by
    have ha : (C₂[c]).proj ((C₂[c]).j a) ∈ K :=
      (Matrix.mem_orthogonalGroup_iff' _ _).mpr ((C₂[c]).j_orthogonal a)
    rw [realPairSpinTest, realPairDescent, map_mul, realPair_modulus_left ha, integral_prod _ (hi a)]
  intro a
  simp only [he]
  have ha := hcoef a
  dsimp only at ha
  rw [ha, Finset.smul_sum]
  exact Finset.sum_congr rfl fun _ _ => smul_comm _ _ _

private theorem realPairSpinTest_rotate (hr : (D[c]).IsPositiveSpinRadial u)
    {d : T[c]} (hd : d ∈ (C₂[c]).orthogonal) (e : T[c]) :
    realPairSpinTest μ η c s u (d*e) = realPairSpinTest μ η c s u (e*d) := by
  let a := (C₂[c]).proj d
  have ha : a ∈ K := hd
  have hg : (D[c]).proj (J[c] d) = realPairBlock (1 : Y) a :=
    (R).proj_toAmbient (D[c]) d
  have ho : J[c] d ∈ (D[c]).orthogonal := by
    change (D[c]).proj (J[c] d) ∈ unitaryCompact ℝ (k+2)
    rw [hg]; exact realPair_orthogonal ha
  unfold realPairSpinTest realPairDescent
  rw [map_mul, map_mul, realPair_modulus_left ha, realPair_modulus_right ha]
  congr 1
  apply integral_congr_ae
  filter_upwards with q
  rw [← integral_realPairRotate η ha (realPairKernel c s u (P[y] q) (d*e))]
  apply integral_congr_ae
  filter_upwards with n
  rw [realPairKernel, realPairKernel, map_mul J[c], map_mul J[c], ← mul_assoc,
    (realSignedSquare_commute_pair c s (P[y] q) d).eq, realPairRotate_lift c hg]
  have he (x b g z : E[c]) : g * x * b * (g * z * g⁻¹) = g * ((x * (b*g) * z) * g⁻¹) := by group
  rw [he, (D[c]).radial_orthogonal hr.radial ho, inv_mul_cancel_right]

omit [η.IsHaarMeasure] in
private theorem realPairSpinTest_vanish (hr : (D[c]).IsPositiveSpinRadial u)
    (e : T[c]) (he : e ∉ (C₂[c]).positive) : realPairSpinTest μ η c s u e = 0 := by
  have hz (t : Y) (n : U) : realPairKernel c s u t e n = 0 := by
    have hn : n.val.val ∈ upperUnipotent (k+2) ℝ :=
      (B).unipotentSubgroup_le_upperUnipotent (show n.val.val ∈ (B).unipotentSubgroup ℝ from
        ⟨n.val,n.property,rfl⟩)
    have hd : n.val.val.val.det = 1 := by
      obtain ⟨hl,hd⟩ := (mem_upperUnipotent_iff _ _ _).mp hn
      have ht : n.val.val.val.IsUpperTriangular := fun i j h => hl i j h
      rw [Matrix.det_of_isUpperTriangular ht]
      simp [hd]
    apply hr.vanish
    rw [RealSpinCover.mem_positive, map_mul, map_mul, RealSpinCover.proj_radicalLift,
      RealSpinRestriction.proj_toAmbient, realPairRestriction_apply, proj_pairSignedSquare,
      Units.val_mul, Matrix.det_mul, hd, mul_one, Units.val_mul,
      Matrix.det_mul, det_realPairBlock_right, Units.val_pow_eq_pow_val, Matrix.det_pow]
    exact not_lt.mpr (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) (le_of_not_gt he))
  simp only [realPairSpinTest, realPairDescent, hz, integral_zero, smul_zero]

theorem realPairSpinTest_radial (hy : IsRegularSemisimple (y ^ 2)) (hu : Continuous u)
    (hk : HasCompactSupport u) (hr : (D[c]).IsPositiveSpinRadial u) :
    (C₂[c]).IsPositiveSpinRadial (realPairSpinTest μ η c s u) := by
  refine ⟨⟨realPairSpinTest_spin μ η s hy hu hk hr,?_,?_⟩,realPairSpinTest_vanish μ η s hr⟩
  · intro a
    apply realPairSpinTest_rotate μ η s hr
    rw [(C₂[c]).mem_orthogonal]
    exact (C₂[c]).j_orthogonal a
  · intro i d hd
    exact realPairSpinTest_rotate μ η s hr ((C₂[c]).orthogonal_reflection hd)

end Langlands.KazhdanPatterson
