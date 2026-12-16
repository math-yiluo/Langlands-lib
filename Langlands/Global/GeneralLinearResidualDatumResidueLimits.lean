import Langlands.Analysis.HeightShiftLimits
import Langlands.Global.GeneralLinearResidualDatumBlockShift

/-! # Separating weighted residues of the translated block sum -/
noncomputable section
open Filter Langlands.Analysis MeasureTheory NumberField
open scoped Topology
open Langlands.Automorphic.DiscreteHeckeIsolation
set_option autoImplicit false
set_option maxHeartbeats 1600000
namespace Langlands.Global.GeneralLinearResidual
variable {b : ℕ}
local notation "Y" => (Fin b → ℝ)
local notation "Z" => (Fin b → ℂ)

/-- Distinct imaginary centres separate different intervals. Within an
interval, the real exponents distinguish the slots. -/
theorem HeightIntervalChart.ae_injective_planeParameter (D : HeightIntervalChart b)
    (x : D.Centre) : ∀ᵐ v, Function.Injective (D.planeParameter x v) := by
  filter_upwards [D.ae_separated_centres] with v hv i j hij
  apply D.slots.injective
  unfold HeightIntervalChart.planeParameter intervalArray at hij
  generalize D.slots i = p, D.slots j = q at hij ⊢
  obtain ⟨k, t⟩ := p
  obtain ⟨l, u⟩ := q
  have he : k = l := hv (by simpa using congrArg Complex.im hij)
  subst l
  have ht : intervalExponent (D.m k) t = intervalExponent (D.m k) u :=
    Complex.ofReal_injective (add_right_cancel hij)
  have htu : t = u := by
    apply Fin.ext
    unfold intervalExponent at ht
    exact_mod_cast add_right_cancel (sub_right_inj.mp ht)
  rw [htu]

namespace DatumGramContour
variable {F : Type} [Field F] [NumberField F] {a : ℕ} {d : Fin b → ℕ}
    {hd : ∑ i, (d i + 1) = a + 1} (C : DatumGramContour F a d hd)
    (hc : C.HasCorootChart) (D : HeightIntervalChart b) (j h : Fin D.k)
    (f : (Fin b → ℝ) → ℂ) (g : Fin C.l → (Fin b → ℂ) → ℂ)

/-- Keep both Laplace weights in the coefficient when taking a transverse residue. -/
def weightedResidue (i : Fin C.l) : Z → ℂ :=
  D.transverseResidue j h fun s => C.laplaceWeight f i s * g i s

/-- It suffices to test a single family of translates, varying the target height. -/
def HasTranslatedGapLimits (s : Z) : Prop :=
  ∀ y : Y, ∃ a : ℂ, Tendsto (fun w : ℂ => D.singletonGap j h (s + w • D.blockDirection) *
    C.blockSum hc f g 0 (-y) (s + w • D.blockDirection)) (𝓝[≠] 0) (𝓝 a)

private theorem tendsto_parameter (s : Z) :
    Tendsto (fun w : ℂ => s + w • D.blockDirection) (𝓝[≠] 0) (𝓝 s) := by
  have h : Continuous (fun w : ℂ => s + w • D.blockDirection) := by fun_prop
  simpa using (h.tendsto 0).mono_left (nhdsWithin_le_nhds (s := {(0 : ℂ)}ᶜ))

variable {C hc D j h f g} {s : Fin b → ℂ}

/-- The distinct limiting permutations separate each weighted coefficient. -/
theorem HasTranslatedGapLimits.tendsto_weightedResidue
    (H : C.HasTranslatedGapLimits hc D j h f g s) (hs : Function.Injective s) (i : Fin C.l) :
    Tendsto (fun w : ℂ => D.singletonGap j h (s + w • D.blockDirection) *
        (C.laplaceWeight f i (s + w • D.blockDirection) * g i (s + w • D.blockDirection)))
      (𝓝[≠] 0) (𝓝 (C.weightedResidue D j h f g i s)) := by
  let p := fun w : ℂ => s + w • D.blockDirection
  let c := fun (k : Fin C.l) (w : ℂ) => D.singletonGap j h (p w) *
    (C.laplaceWeight f k (p w) * g k (p w))
  let t := fun k => s ∘ C.weylOrder hc k
  have hL : HasHeightShiftLimits (𝓝[≠] (0 : ℂ)) Finset.univ
      (fun k w => p w ∘ C.weylOrder hc k) c := by
    intro y
    obtain ⟨a, ha⟩ := H y
    refine ⟨a, ha.congr' (Eventually.of_forall fun w => ?_)⟩
    simp only [blockSum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    have h0 : heightShiftCharacter 0 (p w) = 1 := by simp [heightShiftCharacter]
    unfold p at h0
    simp only [c, weylHeightTest, neg_neg, h0, one_mul, mul_assoc, p]
  have ht (k : Fin C.l) (_ : k ∈ Finset.univ) :
      Tendsto (fun w => p w ∘ C.weylOrder hc k) (𝓝[≠] 0) (𝓝 (t k)) := by
    exact tendsto_pi_nhds.mpr fun r => (tendsto_pi_nhds.mp (tendsto_parameter D s)) _
  have hdif (k : Fin C.l) (_ : k ∈ Finset.univ) (hne : k ≠ i) : t i ≠ t k := by
    intro he
    apply hne.symm
    apply C.weylOrder_injective hc
    exact Equiv.ext fun r => hs (congrFun he r)
  obtain ⟨a, ha⟩ := hL.coefficient ht (Finset.mem_univ i) hdif
  change Tendsto (c i) _ (𝓝 (limUnder (𝓝[≠] (0 : ℂ)) (c i)))
  rwa [ha.limUnder_eq]

/-- Once separated, the coefficients recombine with both height variables. -/
theorem HasTranslatedGapLimits.transverseResidue_eq
    (H : C.HasTranslatedGapLimits hc D j h f g s) (hs : Function.Injective s) (y z : Y) :
    D.transverseResidue j h (C.blockSum hc f g y z) s =
      ∑ i, C.weightedResidue D j h f g i s * weylHeightTest (C.weylOrder hc i) y z s := by
  unfold HeightIntervalChart.transverseResidue
  apply Tendsto.limUnder_eq
  simp only [blockSum, Finset.mul_sum]
  refine tendsto_finsetSum _ fun i _ => ?_
  simp only [← mul_assoc _ (_ * _) (weylHeightTest _ _ _ _)]
  exact (H.tendsto_weightedResidue hs i).mul
    (((weylHeightTest_differentiable (C.weylOrder hc i) y z).continuous.tendsto s).comp
      (tendsto_parameter D s))

/-- The identity holds under the integral on any interval plane where the
translated gap limits exist almost everywhere. The sum stays inside the integral. -/
theorem groupedEntry_transverseResidue_eq (B : HeightIntervalChart b) (x' : B.Centre)
    (H : ∀ᵐ v, C.HasTranslatedGapLimits hc D j h f g (B.planeParameter x' v)) :
    B.groupedEntry x' (fun y z => D.transverseResidue j h (C.blockSum hc f g y z)) =
      B.groupedEntry x' (fun y z s =>
        ∑ i, C.weightedResidue D j h f g i s * weylHeightTest (C.weylOrder hc i) y z s) := by
  funext y z
  unfold HeightIntervalChart.groupedEntry groupedPlanePairing
  congr 1
  apply integral_congr_ae
  filter_upwards [H, B.ae_injective_planeParameter x'] with v hv hs
  exact hv.transverseResidue_eq hs y z

end DatumGramContour
end Langlands.Global.GeneralLinearResidual
