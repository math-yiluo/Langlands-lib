import Langlands.Endoscopy.Weighted.PlaceClassLabels
import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality

/-! # Fourier coefficients of the finite chamber counts -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.HeightBlock.ChamberCells.ClassLabels
open GMFamily
open scoped Classical
universe u v w x y
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {a : Submodule ℝ E} {R : Finset E} {B : HeightBlock.{u,v,w} a} {A : B.ChamberCells R}
  {S : Type*} [AddCommGroup S] {χ : AddChar S ℂ} {d : ℝ} (D : A.ClassLabels χ d)
  (L : Submodule ℝ E) (Q : Finset E) (Γ : AddSubgroup ↥(a ⊓ Lᗮ)) [DiscreteTopology Γ]
  (b : ℂ) (q r : ℕ) (ξ : ↥(a ⊓ Lᗮ))

/-- Sum of the multiplicities of the hits of class `-l`, with the common scale. -/
def hitMass (l : S) : ℂ :=
  ∑ p : A.Index L Q Γ D.inv ξ l, b * (q : ℂ) ^ r * d * Nat.card (D.labels.X p.1.val p.2.1)

variable [Fintype S]

/-- The normalized Fourier transform, with the sign dictated by the class constraint. -/
def hitTrace (ψ : AddChar S ℂ) : ℂ :=
  (∑ l, ψ (-l) * D.hitMass L Q Γ b q r ξ l) / Nat.card S

theorem hitTrace_count (l : S) :
    ∑ ψ : AddChar S ℂ, ψ l * D.hitTrace L Q Γ b q r ξ ψ = D.hitMass L Q Γ b q r ξ l := by
  have hn : (Fintype.card S : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
  simp only [hitTrace, ← mul_div_assoc, ← Finset.sum_div, Finset.mul_sum, ← mul_assoc,
    ← AddChar.map_add_eq_mul]
  rw [Finset.sum_comm, Nat.card_eq_fintype_card, div_eq_iff hn]
  simp only [← Finset.sum_mul, AddChar.sum_apply_eq_ite, add_neg_eq_zero, ite_mul, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  exact mul_comm _ _

theorem hitTrace_eq {ψ θ : AddChar S ℂ} (h : ∀ c, ψ (D.inv c) = θ (D.inv c)) :
    D.hitTrace L Q Γ b q r ξ ψ = D.hitTrace L Q Γ b q r ξ θ := by
  unfold hitTrace hitMass
  congr 1
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ => congrArg (· * _) ?_
  exact (congrArg ψ p.1.property).symm.trans ((h _).trans (congrArg θ p.1.property))

theorem hitTrace_spectrum {P : parabolics R a} (h : B.IntegralBase P L Γ) :
    ClassSpectrum D.inv (fun c => B.truncatedMass R L Q Γ D.inv χ b q r c ξ) χ
      (D.hitTrace L Q Γ b q r ξ χ) := by
  refine ⟨D.hitTrace L Q Γ b q r ξ, rfl, fun l => ?_⟩
  rw [D.hitTrace_count, ← A.sum_residual h]
  exact Finset.sum_congr rfl fun p _ => (D.residual b q r p.1.val p.2.1).symm

variable {L Q Γ b q r ξ}

theorem trace_eq_hitTrace (T : TwistedPoints.{x,y} A L Q Γ D.inv χ b q r ξ)
    (ψ : AddChar S ℂ) : T.trace ψ = D.hitTrace L Q Γ b q r ξ ψ := by
  have hs : ClassSpectrum (fun l : S => -l) (D.hitMass L Q Γ b q r ξ) ψ (T.trace ψ) := by
    refine ⟨T.trace, rfl, fun l => ?_⟩
    rw [T.count, PointFibres.card_eq_sum]
    simp only [neg_inj, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    exact Finset.sum_congr rfl fun p _ => (T.mass l p).trans (D.residual b q r p.1.val p.2.1)
  have hn : (Nat.card S : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  rw [hitTrace, eq_div_iff hn, mul_comm]
  exact hs.inversion

end Langlands.Endoscopy.Weighted.HeightBlock.ChamberCells.ClassLabels
