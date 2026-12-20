import Langlands.Covering.KazhdanPatterson.KPTraceSimpleSpectrum
import Langlands.Covering.KazhdanPatterson.KPTraceLinearPowers

/-! # Integral spectral weights from simple ordinary power traces -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000
set_option backward.isDefEq.respectTransparency false
namespace Langlands.KazhdanPatterson
open _root_.MeasureTheory _root_.MeasureTheory.Measure Global Automorphic
open Langlands.TraceFormula ArchimedeanGL ArchimedeanUnitary
open Langlands.Analysis Langlands.Analysis.OperatorIdeals KPArchRadial

variable {K : Type} [Field K] [NumberField K] {r : ℕ}
local notation "G" => InfiniteAdelicGL K (r+1)
local notation "ν" => leftHaarMeasure K (r+1)
private local instance {F : Type} [CommRing F] [TopologicalSpace F] (n : ℕ) :
    MeasurableSpace (GeneralLinear n F) := borel _
private local instance {F : Type} [CommRing F] [TopologicalSpace F] (n : ℕ) :
    BorelSpace (GeneralLinear n F) := ⟨rfl⟩
private local instance : SecondCountableTopology G := infiniteGL_secondCountableTopology K (r+1)

open scoped Classical

theorem KPTraceSymmetricProducts.smul {D H : Type*} [Group D] [NormedAddCommGroup H] [NormedSpace ℂ H]
    {π : D →* (H →L[ℂ] H)} {T : H →L[ℂ] H} (hs : KPTraceSymmetricProducts π T) (a : ℂ) :
    KPTraceSymmetricProducts π (a • T) := by
  intro x y v
  simp only [_root_.smul_apply, map_smul, hs x y v]

variable [CompactSpace (AdeleQuotient K)] {S : KPLinearIndex K r}
  {g : ℕ → SmoothCompactKernel K (r+1)} {a : ℝ}

omit [CompactSpace (AdeleQuotient K)] in
private theorem simple_of_action
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (π : G →* (H →L[ℂ] H)) (hu : IsIrreducibleUnitaryRepresentation π)
    (A : SmoothCompactKernel K (r+1) → (H →L[ℂ] H))
    (hint : ∀ f, IsIntegratedOperator ν π f (A f)) (htc : ∀ f, IsTraceClass (A f))
    (hf : IsScaledPowerFamily ν (fun j => (g j).val.val) a) (hne : A (g 0) ≠ 0)
    (hs : KPTraceSymmetricProducts π (A (g 1))) :
    ∃ (u : ℕ → ℂ) (m : ℂ → ℕ), KPTracePowerValues hf.powerBound u m ∧
      (∃ z : ℂ, z ≠ 0 ∧ m z = 1) ∧
      ∀ k : ℕ, operatorTrace (A (g (2*k+1))) = (a : ℂ) * u k := by
  have : IsInvInvariant ν := kpTraceLinearHaar_inv
  have hn : ∀ y x, ‖π y x‖ = ‖x‖ := fun y x =>
    (LinearMap.norm_map_iff_inner_map_map (π y)).mpr (hu.1.2 y) x
  have hm : ∀ x, AEStronglyMeasurable (fun y => π y x) ν := fun x =>
    (show Continuous (fun y => π y x) from
      hu.1.1.comp (continuous_id.prodMk continuous_const)).aestronglyMeasurable
  have he (j : ℕ) : hf.integrated π hn hm j = A (g j) := by
    ext1 x
    exact (hint (g j) x).symm
  let T := hf.levelOperator π hn hm 1
  have ht : IsTraceClass T := hf.levelOperator_traceClass π hn hm 1 (by
    rw [one_mul, he]
    exact htc _)
  have ht' := hf.levelOperator_symmetric π hn hm 1 (fun _ _ => rfl) (fun _ => Commute.one_left _)
  have hnz : T ≠ 0 := by
    rw [show T = (a : ℂ)⁻¹ • hf.integrated π hn hm 1 by simp [T, IsScaledPowerFamily.levelOperator]]
    exact smul_ne_zero (inv_ne_zero (Complex.ofReal_ne_zero.mpr hf.1.ne'))
      (hf.integrated_one_ne_zero π hn hm (by rw [he]; exact hne))
  have htS : KPTraceSymmetricProducts π T := by
    simp only [T, IsScaledPowerFamily.levelOperator, one_mul, he]
    exact hs.smul _
  have hp := KPTracePowerValues.of_operator T ht ht' (hf.norm_levelOperator_one π hn hm)
  have htr := operatorTrace_star_mul_self_pow_ne_zero T ht hnz 0
  rw [ht'.isSelfAdjoint.star_eq, pow_one, ← sq] at htr
  refine ⟨_, _, hp, ?_, ?_⟩
  · obtain ⟨z, hz, hz'⟩ := hp.exists_ne_zero (k := 1) htr
    refine ⟨z,hz,?_⟩
    rw [ite_eq_right hz] at hz' ⊢
    exact KPTraceSymmetricProducts.simpleSpectrum htS hu.2 z hz (Nat.pos_of_ne_zero hz')
  intro k
  have hpow := hf.levelOperator_moment π hn hm 1 (fun _ => Commute.one_left _) 1 (one_mul _) k
  rw [smul_mul_assoc, one_mul, one_mul, he] at hpow
  have hk : IsTraceClass (T ^ (k+1)) := by
    rw [pow_succ]
    exact isTraceClass_postcomp _ _ ht
  rw [← hpow]
  exact operatorTrace_smul _ _ hk

/-- One nonzero ordinary eigenvalue occurs exactly once. -/
theorem KPTraceLinearPowers.simple (h : KPTraceLinearPowers S g a)
    (hs : KPTraceSymmetricProducts (kpLinearInfiniteRepresentation S) (kpLinearInfiniteOperator S (g 1))) :
    ∃ (u : ℕ → ℂ) (m : ℂ → ℕ), KPTracePowerValues h.1.powerBound u m ∧
      (∃ z : ℂ, z ≠ 0 ∧ m z = 1) ∧
      ∀ k : ℕ, operatorTrace (kpLinearInfiniteOperator S (g (2*k+1))) = (a : ℂ) * u k :=
  simple_of_action (kpLinearInfiniteRepresentation S) (kpLinearInfiniteRepresentation_irreducible S)
    (kpLinearInfiniteOperator S) (kpLinearInfiniteOperator_integrated S)
    (kpLinearInfiniteOperator_traceClass S) h.1 h.2 hs

/-- The scalar relating the two trace formulas is retained explicitly. -/
def KPTraceSimplePowersStatement (S : KPLinearIndex K r) (g : ℕ → SmoothCompactKernel K (r+1)) (a : ℝ) : Prop :=
  KPTraceLinearPowers S g a →
  KPTraceSymmetricProducts (kpLinearInfiniteRepresentation S) (kpLinearInfiniteOperator S (g 1)) →
  ∀ {I X : Type} {R : ℝ} {v : I → ℕ → ℂ} {m : I → ℂ → ℕ},
  (∀ i, KPTracePowerValues R (v i) (m i)) → ∀ (A : X → ℂ) (B : X → I → ℂ) (b : ℂ),
  (∀ x k, HasSum (fun i => b * (B x i * v i k))
    (A x * operatorTrace (kpLinearInfiniteOperator S (g (2*k+1))))) →
  ∃ z : ℂ, z ≠ 0 ∧ ∀ x, HasSum (fun i => (m i z : ℂ) * (b / a * B x i)) (A x)

theorem kpTraceSimplePowers : KPTraceSimplePowersStatement S g a := by
  intro h hs I X R v m hv A B b H
  obtain ⟨u,l,hu,⟨z,hz,hl⟩,he⟩ := h.simple hs
  have ha : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr h.1.1.ne'
  refine ⟨z,hz,fun x => ?_⟩
  have hh := (hu.mono (le_max_left _ R)).isolate (fun i => (hv i).mono (le_max_right _ _))
    (A x * a) (fun i => b * B x i) (fun k => by simpa only [he, mul_assoc] using H x k) z hz
  rw [hl,Nat.cast_one,mul_one] at hh
  have hd := hh.div_const (a : ℂ)
  rw [mul_div_cancel_right₀ _ ha] at hd
  exact hd.congr_fun fun i => by ring

end Langlands.KazhdanPatterson
