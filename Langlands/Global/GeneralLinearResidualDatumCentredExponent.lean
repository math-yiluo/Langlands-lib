import Langlands.Global.GeneralLinearResidualDatumNormTwists

/-! # The central relation among the exponents of a detecting datum -/

noncomputable section
set_option autoImplicit false
namespace Langlands.Global.GeneralLinearResidual
open Langlands.Automorphic.DiscreteHeckeIsolation

variable {r : ℕ} {D : Fin r → ℕ} {g f : (Fin r → ℝ) → ℂ} {s : Fin r → ℂ}

/-- The nonzero function transforms by the given character under all projected shifts. -/
def IsDatumHeightEigenfunction {r : ℕ} (D : Fin r → ℕ) (g : (Fin r → ℝ) → ℂ)
    (s : Fin r → ℂ) : Prop :=
  g ≠ 0 ∧ ∀ x y, g (x + cuspidalDatumCentreProjection D y) =
    Complex.exp (-(∑ i, s i * y i)) * g x

theorem datumCentreProjection_basis_sum (D : Fin r → ℕ) (y : Fin r → ℝ) :
    cuspidalDatumCentreProjection D y =
      ∑ i, y i • cuspidalDatumCentreProjection D (Pi.single i 1) := by
  funext j
  simp only [cuspidalDatumCentreProjection, Finset.sum_apply, Pi.sub_apply, Pi.smul_apply,
    smul_eq_mul, Pi.single_apply, Finset.sum_ite_eq', Finset.mem_univ, ite_true, mul_sub,
    Finset.sum_sub_distrib, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, ← Finset.sum_mul]
  ring

theorem isDatumHeightEigenfunction_of_basis (hne : g ≠ 0)
    (he : ∀ i (t : ℝ) x, g (x + t • cuspidalDatumCentreProjection D (Pi.single i 1)) =
      Complex.exp (-(s i) * t) * g x) : IsDatumHeightEigenfunction D g s := by
  refine ⟨hne, fun x y => ?_⟩
  rw [datumCentreProjection_basis_sum]
  suffices ∀ I : Finset (Fin r), g (x + ∑ i ∈ I, y i • cuspidalDatumCentreProjection D (Pi.single i 1)) =
      Complex.exp (-(∑ i ∈ I, s i * y i)) * g x from this _
  intro I
  induction I using Finset.induction_on with
  | empty => simp
  | @insert i I hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi, add_left_comm, add_comm _ (x + _),
      he, ih, neg_add, Complex.exp_add, neg_mul, mul_assoc]

theorem HasDatumHeightExponent.exists_eigenfunction (h : HasDatumHeightExponent D f s) :
    ∃ g ∈ heightTranslateSpan f, Continuous g ∧ IsDatumHeightEigenfunction D g s := by
  obtain ⟨g, hg, hc, hne, he⟩ := h
  exact ⟨g, hg, hc, isDatumHeightEigenfunction_of_basis hne he⟩

private theorem exp_const_mul_eq_one {z : ℂ}
    (h : ∀ t : ℝ, Complex.exp (z * t) = 1) : z = 0 := by
  have hd : HasDerivAt (fun t : ℝ => (t : ℂ)) 1 0 := by
    change HasDerivAt Complex.ofRealCLM 1 0
    simpa using (Complex.ofRealCLM.hasFDerivAt (x := (0 : ℝ))).hasDerivAt
  have he := (hd.const_mul z).cexp
  have he' : HasDerivAt (fun t : ℝ => Complex.exp (z * t)) 0 0 := by
    rw [show (fun t : ℝ => Complex.exp (z * t)) = fun _ => 1 from funext h]
    exact hasDerivAt_const _ _
  simpa using he.unique he'

/-- Projected shifts kill the central line. The logarithmic weights therefore sum
to zero with multiplicities equal to the block ranks. -/
theorem IsDatumHeightEigenfunction.centred (h : IsDatumHeightEigenfunction D g s) :
    ∑ i, s i * ((D i + 1 : ℕ) : ℂ) = 0 := by
  obtain ⟨x, hx⟩ := Function.ne_iff.mp h.1
  change g x ≠ 0 at hx
  let w := fun i => ((D i + 1 : ℕ) : ℝ)
  have hp (t : ℝ) : cuspidalDatumCentreProjection D (fun i => w i * t) = 0 := by
    by_cases hr : Nonempty (Fin r)
    · have hpos : 0 < ∑ i, w i := Finset.sum_pos (fun i _ => by unfold w; positivity)
        Finset.univ_nonempty
      change (fun i => w i * t) - ((∑ i, w i * t) / (∑ i, w i)) • w = 0
      rw [← Finset.sum_mul, mul_comm, mul_div_cancel_right₀ _ hpos.ne']
      funext i
      simp [mul_comm]
    · funext i
      exact (hr ⟨i⟩).elim
  apply neg_eq_zero.mp
  apply exp_const_mul_eq_one
  intro t
  have he := h.2 x (fun i => w i * t)
  rw [hp, add_zero] at he
  apply mul_right_cancel₀ hx
  rw [one_mul, neg_mul, Finset.sum_mul]
  simpa only [w, Complex.ofReal_mul, Complex.ofReal_natCast, mul_assoc] using he.symm

theorem HasDatumHeightExponent.centred (h : HasDatumHeightExponent D f s) :
    ∑ i, s i * ((D i + 1 : ℕ) : ℂ) = 0 := by
  obtain ⟨_, _, _, he⟩ := h.exists_eigenfunction
  exact he.centred

end Langlands.Global.GeneralLinearResidual
