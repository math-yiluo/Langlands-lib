import Langlands.Global.HermitianSplitGram
import Langlands.Global.SimilitudeFiniteTraceTransport

/-! # Trace normalization on a pair of split orders -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 900000
set_option maxRecDepth 4096
open Langlands.Shimura Langlands.Shimura.AlgebraInvolution Module MeasureTheory
open scoped TensorProduct ENNReal Classical

namespace Langlands.Global.WeilSiegel
attribute [local instance] finiteAdelicBorel

variable {B : Type} [Ring B] [Algebra ℚ B] [Module.Finite ℚ B] [IsSimpleRing B]
    {σ τ τ' : AlgebraInvolution ℚ B} {Λ Γ Γ' : Subring B} {M N m : ℕ}
    {μ : Measure τ.FiniteAdelicPoints} {μ' : Measure τ'.FiniteAdelicPoints}
    {a a' : rationalLevels σ}
local notation "A" => ℝ ⊗[ℚ] B
local notation "j" => (Algebra.TensorProduct.includeRight : B →ₐ[ℚ] A)

/-- The square root of the absolute trace determinant in the transported line basis. -/
def frameLineWeight (a : rationalLevels σ) (ht : IsFrameAdjoint σ (a:B) τ)
    (β : Basis (Fin m) ℝ σ.realSkew) : ℝ :=
  Real.sqrt |(τ.realSkewTraceForm.toMatrix
    ((IsFrameAdjoint.lineTwist (a := a) ht).lineBasis (ht.unit.map j) β)).det|

private theorem cancel_level_factor {x y : ℝ≥0∞} {d d' c : ℝ} (hc : 0 < c)
    (h : x^2 * ENNReal.ofReal (c * |d|) = y^2 * ENNReal.ofReal (c * |d'|)) :
    x * ENNReal.ofReal (Real.sqrt |d|) = y * ENNReal.ofReal (Real.sqrt |d'|) := by
  rw [ENNReal.ofReal_mul hc.le,ENNReal.ofReal_mul hc.le,mul_left_comm,mul_left_comm (y^2)] at h
  have h' := (ENNReal.mul_right_inj (ENNReal.ofReal_pos.mpr hc).ne' ENNReal.ofReal_ne_top).mp h
  apply ENNReal.rpow_left_injective (x := ((2:ℕ):ℝ)) (by norm_num)
  dsimp only
  rw [ENNReal.rpow_natCast, ENNReal.rpow_natCast, mul_pow, mul_pow,
    ← ENNReal.ofReal_pow (Real.sqrt_nonneg _), ← ENNReal.ofReal_pow (Real.sqrt_nonneg _),
    Real.sq_sqrt (abs_nonneg _),Real.sq_sqrt (abs_nonneg _)]
  exact h'

private theorem trace_two_orders [μ.IsHaarMeasure] [μ'.IsHaarMeasure]
    (hΛ : σ.IsStableOrder Λ) (hΓ : τ.IsStableOrder Γ) (hΓ' : τ'.IsStableOrder Γ')
    (h : AreFiniteCongruenceTraceCompatible τ τ' μ μ' Λ) :
    ∃ L : ℕ, 0 < L ∧ ∀ N : ℕ, 0 < N → L ∣ N →
      ∀ (b : Basis (Fin (finrank ℤ (τ.congruenceLieLattice Γ N))) ℤ (τ.congruenceLieLattice Γ N))
        (b' : Basis (Fin (finrank ℤ (τ'.congruenceLieLattice Γ' N))) ℤ (τ'.congruenceLieLattice Γ' N)),
        τ.finiteCongruenceTraceVolume μ b = τ'.finiteCongruenceTraceVolume μ' b' := by
  obtain ⟨p,hp,h₁⟩ := similitudeCongruenceVolumeOrderIndependence B τ μ inferInstance Γ Λ
    hΓ.fg hΓ.span hΛ.fg hΛ.span
  obtain ⟨q,hq,h₂⟩ := similitudeCongruenceVolumeOrderIndependence B τ' μ' inferInstance Λ Γ'
    hΛ.fg hΛ.span hΓ'.fg hΓ'.span
  obtain ⟨r,hr,h₃⟩ := h
  refine ⟨p*q*r,by positivity,?_⟩
  intro N hn hd b b'
  let : Module.IsTorsionFree ℤ B := Module.IsTorsionFree.trans_faithfulSMul ℤ ℚ B
  let : Module.Finite ℤ (τ.congruenceLieLattice Λ N) :=
    Module.Finite.of_fg (congruenceLieLattice_fg τ Λ hΛ.fg hΛ.span hn)
  let : Module.Finite ℤ (τ'.congruenceLieLattice Λ N) :=
    Module.Finite.of_fg (congruenceLieLattice_fg τ' Λ hΛ.fg hΛ.span hn)
  let f := finBasis ℤ (τ.congruenceLieLattice Λ N)
  let g := finBasis ℤ (τ'.congruenceLieLattice Λ N)
  have hpq := (dvd_mul_right (p*q) r).trans hd
  exact (h₁ N hn ((dvd_mul_right p q).trans hpq) b f).trans
    ((h₃ N hn ((dvd_mul_left r (p*q)).trans hd) f g).trans
      (h₂ N hn ((dvd_mul_left q p).trans hpq) g b'))

/-- At sufficiently divisible positive levels the finite masses weighted by
the two real line determinants agree. Both weighted lattices use the same M. -/
theorem frameLineWeight_mul_eq [μ.IsHaarMeasure] [μ'.IsHaarMeasure]
    (hΛ : σ.IsStableOrder Λ) (h : IsEvenFrameLattice τ (weightedFrameLattice (a:B) Λ M))
    (h' : IsEvenFrameLattice τ' (weightedFrameLattice (a':B) Λ M))
    (ht : IsFrameAdjoint σ (a:B) τ) (ht' : IsFrameAdjoint σ (a':B) τ')
    (hm : 0 < M) (hΓ : τ.IsStableOrder h.order) (hΓ' : τ'.IsStableOrder h'.order)
    (b : Basis (Fin m) ℤ (frameSkewLattice σ Λ))
    (hc : AreFiniteCongruenceTraceCompatible τ τ' μ μ' Λ) :
    ∃ L : ℕ, 0 < L ∧ ∀ N : ℕ, 0 < N → L ∣ N →
      μ (τ.congruencePoints h.order N) * ENNReal.ofReal (frameLineWeight a ht (frameRealSkewBasis hΛ b)) =
      μ' (τ'.congruencePoints h'.order N) * ENNReal.ofReal (frameLineWeight a' ht' (frameRealSkewBasis hΛ b)) := by
  obtain ⟨L,hL,hcmp⟩ := trace_two_orders hΛ hΓ hΓ' hc
  refine ⟨L,hL,?_⟩
  intro N hn hd
  let : Module.IsTorsionFree ℤ B := Module.IsTorsionFree.trans_faithfulSMul ℤ ℚ B
  let : Module.Finite ℤ (τ.congruenceLieLattice h.order N) :=
    Module.Finite.of_fg (congruenceLieLattice_fg τ _ hΓ.fg hΓ.span hn)
  let : Module.Finite ℤ (τ'.congruenceLieLattice h'.order N) :=
    Module.Finite.of_fg (congruenceLieLattice_fg τ' _ hΓ'.fg hΓ'.span hn)
  have he := hcmp N hn hd (finBasis ℤ _) (finBasis ℤ _)
  unfold finiteCongruenceTraceVolume at he
  rw [IsEvenFrameLattice.abs_traceGramDet (a := a) ht.unit hΛ h ht hm hΓ hn.ne' b,
      IsEvenFrameLattice.abs_traceGramDet (a := a') ht'.unit hΛ h' ht' hm hΓ' hn.ne' b] at he
  have hdB := Module.finrank_pos (R := ℚ) (M := B)
  exact cancel_level_factor (by positivity) he

end Langlands.Global.WeilSiegel
