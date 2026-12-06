import Langlands.Shimura.Coefficients.AlgebraicOrbitContinuityProof
import Mathlib.Algebra.DualNumber
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add

/-! # First jets of actual similitude coordinates -/

noncomputable section

set_option autoImplicit false

namespace Langlands.Shimura.AlgebraInvolution

open MvPolynomial
open scoped TensorProduct

variable {K : Type} {A : Type*} [CommRing K] [Ring A] [Algebra K A]
variable {ι : Type} [Fintype ι] (σ : AlgebraInvolution K A) (b : Module.Basis ι K A)
variable [Algebra K ℂ]

/-- The dual-number frame records the value and derivative of each coordinate
of an actual curve of similitudes. -/
def SimilitudeCoordinateJet (g : ℝ → σ.Points ℂ) (q : σ.Points (DualNumber ℂ)) (t : ℝ) : Prop :=
  ∀ i, (σ.similitudeValues b q i).fst = σ.similitudeValues b (g t) i ∧
    HasDerivAt (fun s => σ.similitudeValues b (g s) i) (σ.similitudeValues b q i).snd t

private theorem polynomial_jet {J : Type} (p : MvPolynomial J K)
    (g : ℝ → J → ℂ) (q : J → DualNumber ℂ) (t : ℝ)
    (h : ∀ i, (q i).fst = g t i ∧ HasDerivAt (fun s => g s i) (q i).snd t) :
    (aeval q p).fst = aeval (g t) p ∧
      HasDerivAt (fun s => aeval (g s) p) (aeval q p).snd t := by
  induction p using MvPolynomial.induction_on with
  | C a =>
      simp only [aeval_C, TrivSqZeroExt.algebraMap_eq_inl', TrivSqZeroExt.fst_inl,
        TrivSqZeroExt.snd_inl]
      exact ⟨True.intro, hasDerivAt_const t _⟩
  | add p p' hp hp' =>
      simp only [map_add, TrivSqZeroExt.fst_add, TrivSqZeroExt.snd_add]
      exact ⟨congrArg₂ (· + ·) hp.1 hp'.1, hp.2.add hp'.2⟩
  | mul_X p i hp =>
      have hq : aeval q (p * X i) = aeval q p * q i := by
        rw [_root_.map_mul, aeval_X]
      have hg (s : ℝ) : aeval (g s) (p * X i) = aeval (g s) p * g s i := by
        rw [_root_.map_mul, aeval_X]
      simp only [hq, hg, TrivSqZeroExt.fst_mul]
      refine ⟨by rw [hp.1, (h i).1], ?_⟩
      convert! hp.2.mul (h i).2 using 1
      simp only [TrivSqZeroExt.snd_mul, op_smul_eq_smul, smul_eq_mul,
        hp.1, (h i).1, mul_comm, add_comm]

/-- A jet on the coordinates gives the jet of every regular function on the
similitude group. -/
theorem SimilitudeCoordinateJet.regularFunction
    {g : ℝ → σ.Points ℂ} {q : σ.Points (DualNumber ℂ)} {t : ℝ}
    (h : σ.SimilitudeCoordinateJet b g q t) (f : σ.similitudeCoordinateRing b) :
    (σ.similitudeHom b q f).fst = σ.similitudeHom b (g t) f ∧
      HasDerivAt (fun s => σ.similitudeHom b (g s) f) (σ.similitudeHom b q f).snd t := by
  obtain ⟨p, hp⟩ := Ideal.Quotient.mkₐ_surjective K (σ.similitudeIdeal b) f
  change σ.similitudeQuotient b p = f at hp
  rw [← hp]
  have hq := σ.similitudeHom_quotient b q p
  have hg (s : ℝ) := σ.similitudeHom_quotient b (g s) p
  simp_rw [hq, hg]
  exact polynomial_jet p
    (fun s => σ.similitudeValues b (g s)) (σ.similitudeValues b q) t h

end Langlands.Shimura.AlgebraInvolution
