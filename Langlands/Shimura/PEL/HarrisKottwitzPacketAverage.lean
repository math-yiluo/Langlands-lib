import Langlands.Shimura.PEL.HarrisKottwitzRealTests
import Langlands.Analysis.OperatorTraceProof

/-! # Trace and stable orbital integrals of the Harris packet average -/

noncomputable section

open Algebra NumberField MeasureTheory
open Langlands.Analysis.OperatorIdeals Langlands.TraceFormula
open scoped BigOperators

set_option autoImplicit false
set_option quotPrecheck false

namespace Langlands.Shimura.KottwitzReal

universe u v w a h

variable {E : Type u} {F : Type v} {A : Type w}
  [Field E] [NumberField E] [NumberField.IsTotallyReal E]
  [Field F] [NumberField F] [NumberField.IsTotallyComplex F]
  [Algebra E F] [IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A]
  {n : ℕ} (D : CentralSimpleUnitaryData E F A n)
  {Φ : (E →+* ℝ) → (F →+* ℂ)} (C : HarrisSignatureCharts D.toSecondKindInvolution n Φ)

local notation "σ" => D.rationalInvolution
local notation "G" => AlgebraInvolution.Points σ ℝ
local notation "G₁" => ↥(normOne σ)

/-- The integrated trace of the packet average is the average of the individual traces. -/
theorem hasTrace_packetAverage
    (P : RealRepresentation.{u,v,w,h} D C) (μ : Measure G₁)
    {χ : Subgroup.center G →* ℂˣ} {m : ℕ} (f : Fin m → TestFunction σ χ)
    (z : Fin m → ℂ) (hf : ∀ i, P.HasTrace μ (f i).toFun (z i)) :
    P.HasTrace μ (packetAverage D f) ((m : ℂ)⁻¹ * ∑ i, z i) := by
  classical
  choose T hclass htrace hT using hf
  have hsum (s : Finset (Fin m)) :
      IsTraceClass (∑ i ∈ s, T i) ∧ operatorTrace (∑ i ∈ s, T i) = ∑ i ∈ s, z i := by
    induction s using Finset.induction_on with
    | empty => simpa only [Finset.sum_empty, operatorTrace_zero] using
        And.intro (isTraceClass_zero (E := P.Space)) (rfl : (0 : ℂ) = 0)
    | insert i s hi ih =>
      simp only [Finset.sum_insert hi]
      exact ⟨isTraceClass_add _ _ (hclass i) ih.1,
        (operatorTrace_add _ _ (hclass i) ih.1).trans (congrArg₂ (· + ·) (htrace i) ih.2)⟩
  let c : ℂ := (m : ℂ)⁻¹
  refine ⟨c • ∑ i, T i, isTraceClass_smul c _ (hsum Finset.univ).1,
    (operatorTrace_smul c _ (hsum Finset.univ).1).trans
      (congrArg (c * ·) (hsum Finset.univ).2), ?_⟩
  intro x
  have hpoint (g : G₁) :
      packetAverage D f g • P.action g x = c • ∑ i, (f i).toFun g • P.action g x := by
    simp only [packetAverage, mul_smul, Finset.sum_smul, c]
  simp_rw [hpoint]
  refine ⟨Integrable.smul c (integrable_finsetSum Finset.univ fun i _ => (hT i x).1), ?_⟩
  rw [integral_smul c, integral_finsetSum Finset.univ (fun i _ => (hT i x).1)]
  simp only [smul_apply, sum_apply, fun i => (hT i x).2]

variable {L : Type} [Field L] [Algebra ℚ L] [Algebra L ℂ]
  {W : Type a} [AddCommGroup W] [Module L W] [Module.Finite ℚ A]
  (ρ : (D.rationalInvolution.baseChange L).AlgebraicRepresentation W)

/-- The stable orbital values shared by every member of a nonempty family
also hold for its packet average. -/
def HarrisKottwitzPacketAverageStatement : Prop :=
  ∀ (μ : Measure G₁) {χ : Subgroup.center G →* ℂˣ} {m : ℕ},
    0 < m → ∀ (f : Fin m → TestFunction σ χ),
    (∀ i, HasStableOrbitalValues D C ρ μ (f i).toFun) →
    HasStableOrbitalValues D C ρ μ (packetAverage D f)

theorem hasStableOrbitalValues_packetAverage : HarrisKottwitzPacketAverageStatement D C ρ := by
  intro μ χ m hm f hf γ hγ M
  let orbit (i : Fin M.size) (j : Fin m) :=
    twistedOrbitFunction (MonoidHom.id G₁) (normalized σ (M.representatives i))
      (orbitalTest D (M.representatives i) (f j).toFun)
  have hintegrable (i : Fin M.size) (j : Fin m) :
      Integrable (orbit i j) (M.orbital i).quotient := (hf j γ hγ M).1 i
  have havg (i : Fin M.size) :
      twistedOrbitFunction (MonoidHom.id G₁) (normalized σ (M.representatives i))
          (orbitalTest D (M.representatives i) (packetAverage D f)) =
        fun q => (m : ℂ)⁻¹ * ∑ j, orbit i j q := by
    funext q
    induction q using Quotient.inductionOn with
    | h x => rfl
  have horbital (i : Fin M.size) :
      orbitalIntegral (normalized σ (M.representatives i)) (M.orbital i).quotient
          (orbitalTest D (M.representatives i) (packetAverage D f)) =
        (m : ℂ)⁻¹ * ∑ j, ∫ q, orbit i j q ∂(M.orbital i).quotient := by
    unfold orbitalIntegral twistedOrbitalIntegral
    rw [havg, integral_const_mul, integral_finsetSum Finset.univ (fun j _ => hintegrable i j)]
  have hstable : stableOrbitalIntegral D C M (packetAverage D f) =
      (m : ℂ)⁻¹ * ∑ j, stableOrbitalIntegral D C M (f j).toFun := by
    simp only [stableOrbitalIntegral, horbital, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _
  refine ⟨fun i => ?_, fun he => ?_, fun he => ?_⟩
  · rw [havg]
    exact (integrable_finsetSum Finset.univ fun j _ => hintegrable i j).const_mul _
  · simp [hstable, fun j => (hf j γ hγ M).2.1 he]
  · simp only [hstable, fun j => (hf j γ hγ M).2.2 he, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    exact inv_mul_cancel_left₀ (Nat.cast_ne_zero.mpr hm.ne') _

end Langlands.Shimura.KottwitzReal
