import Langlands.Covering.KazhdanPatterson.KPTraceRealRadialPair
import Langlands.Covering.KazhdanPatterson.KPTraceSpinTest

/-! # Real linear and spin Abel transforms of all positive powers -/

noncomputable section
set_option maxHeartbeats 700000
namespace Langlands.KazhdanPatterson
open Langlands.GeneralLinear Langlands.Analysis Langlands.Global.RankinSelbergGlobal.RealIwasawa
open MeasureTheory MeasureTheory.Measure KPArchRadial
open scoped CompactlySupported Matrix.Norms.Operator

variable {m : ℕ}
local notation "A" => (Fin m → ℝ)
local notation "GL" => Langlands.GeneralLinear m ℝ
local notation "N" => (upperUnipotent m ℝ)

namespace RealTriangularLift

/-- Triangular coordinates in the linear group. -/
def linear (m : ℕ) : RealTriangularLift m (Langlands.GeneralLinear m ℝ) where
  proj := MonoidHom.id _
  continuous_proj := continuous_id
  lift x := torus x.1 * x.2.val
  continuous_lift := (continuous_torus.comp continuous_fst).mul (continuous_subtype_val.comp continuous_snd)
  lift_one := by change torus (0 : Fin m → ℝ) * 1 = 1; rw [torus_zero, mul_one]
  proj_lift _ := rfl
  lift_mul x y := by
    change _ = torus (x.1 + y.1) * (torus (-y.1) * x.2.val * torus (- -y.1) * y.2.val)
    rw [torus_add, neg_neg, torus_neg]
    group

/-- The square root of the determinant correction in logarithmic coordinates. -/
def detFactor (t : A) : ℝ := Real.sqrt ((∏ i, Real.exp (t i)) ^ (m-1))

theorem detFactor_add (s t : A) : detFactor (s+t) = detFactor s * detFactor t := by
  simp only [detFactor, Pi.add_apply, Real.exp_add, Finset.prod_mul_distrib, mul_pow]
  rw [Real.sqrt_mul (by positivity)]

theorem detFactor_entry (t : A) (z : UpperEntryPair m → ℝ) :
    Real.sqrt (‖((linear m).entry t z).val.det‖ ^ (m-1)) = detFactor t := by
  have hd : ((linear m).entry t z).val = realTriangularMatrix (Real.exp ∘ t) z :=
    (linear m).proj_entry t z
  simp only [hd, det_realTriangularMatrix, Function.comp_apply]
  rw [Real.norm_of_nonneg (Finset.prod_nonneg fun i _ =>
    (Real.exp_pos (t i)).le)]
  rfl

end RealTriangularLift
open RealTriangularLift

theorem IsRealAbelSequence.detFactor_mul {a : ℝ} {B : ℕ → A → ℂ} (h : IsRealAbelSequence a B) :
    IsRealAbelSequence a (fun n t => (detFactor t : ℂ) * B n t) := by
  intro n t
  dsimp only
  rw [h, mul_left_comm, ← integral_const_mul]
  congr 1
  refine integral_congr_ae (Filter.Eventually.of_forall fun s => ?_)
  dsimp only
  have he : detFactor t = detFactor s * detFactor (t-s) := by rw [← detFactor_add, add_sub_cancel]
  rw [he, Complex.ofReal_mul]
  ring

namespace RealSpinCover
variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
  (C : RealSpinCover m G) [MeasurableSpace (upperUnipotent m ℝ)] [BorelSpace (upperUnipotent m ℝ)]

/-- Equality for the first powers in raw upper-entry normalization. -/
theorem abel_realPair (c : ℝ) (t : A) :
    (detFactor t : ℂ) * (linear m).abel realUnipotentVolume (realSource m c) t =
      C.abel realUnipotentVolume (C.test (realTarget m c)) ((2 : ℝ) • t) := by
  let F := realSource m c
  let J := C.test (realTarget m c)
  have hd := (linear m).abel_double C.toRealTriangularLift (F := fun g => (detFactor t : ℂ) * F g)
    (J := J) (continuous_const.mul F.continuous) (F.hasCompactSupport.mul_left)
    J.continuous J.hasCompactSupport t (C.isSpinTriangular ((2 : ℝ) • t))
  have h : (linear m).abel realUnipotentVolume (fun g => (detFactor t : ℂ) * F g) t =
      C.abel realUnipotentVolume J ((2 : ℝ) • t) := by
    apply hd
    intro y z u _ L R L' R' hg hh
    have he := realRadialPair_eq c (g := (linear m).entry t y) (h := C.proj (C.entry ((2 : ℝ) • t) z))
      (u := u) (L := L) (R := R) (L' := L') (R' := R') hg hh
    rw [detFactor_entry, Complex.real_smul] at he
    unfold F J
    rw [he, test_apply, coefficient_of_mem _ (C.entry_mem_positive _ _), smul_comm]
  rw [abel_eq_integral_entry, integral_const_mul, ← abel_eq_integral_entry] at h
  exact h

private instance : SecondCountableTopology GL :=
  Units.isOpenEmbedding_val.isEmbedding.secondCountableTopology
private instance : LocallyCompactSpace GL :=
  Units.isOpenEmbedding_val.locallyCompactSpace

variable [SecondCountableTopology G] [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G]
  [MeasurableSpace (Langlands.GeneralLinear m ℝ)] [BorelSpace (Langlands.GeneralLinear m ℝ)]
  (μ : Measure (Langlands.GeneralLinear m ℝ)) [μ.IsHaarMeasure]
  (ν : Measure G) [ν.IsHaarMeasure] [ν.IsMulRightInvariant]

/-- A single positive scaling constant works at every cutoff and every positive power.
The index `n` denotes the convolution power with `n+1` factors. -/
theorem exists_abel_realPair_powers :
    ∃ a : ℝ, 0 < a ∧ ∀ (c : ℝ) (n : ℕ) (t : A),
      (detFactor t : ℂ) * (linear m).abel realUnipotentVolume
        (compactlySupportedMulConvolutionPowers μ (realSource m c) n) t =
      (a : ℂ)^n * C.abel realUnipotentVolume
        (compactlySupportedMulConvolutionPowers ν (C.test (realTarget m c)) n) ((2 : ℝ) • t) := by
  obtain ⟨b,hb,hB⟩ := exists_linear_abel_factor realUnipotentVolume μ (linear m) rfl
  obtain ⟨d,hd,hD⟩ := C.exists_spin_abel_factor realUnipotentVolume ν C.j C.continuous_j
    C.reflections C.positive C.isOpen_positive C.lift_mem_positive C.j_mem_positive
    C.exists_lift_mul_spin
  refine ⟨b / (d * 2^m), by positivity, ?_⟩
  intro c n t
  have hs := (hB (realSource m c) (realSource_right c) (realSource_left c)).detFactor_mul
  have ht := hD (C.test (realTarget m c))
    (C.isSpinRadial_test _ (realTarget_left c) (realTarget_right c))
    (C.test_of_notMem _)
  have he := hs.double ht hd (a := 1) (fun x => by
    rw [one_mul]
    exact C.abel_realPair c x) n t
  simpa only [one_pow, one_mul] using he

end RealSpinCover
end Langlands.KazhdanPatterson
