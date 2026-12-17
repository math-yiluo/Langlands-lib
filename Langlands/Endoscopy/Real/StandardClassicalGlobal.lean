import Langlands.Endoscopy.Real.LocalFormProduct
import Mathlib.Analysis.Complex.Norm
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fin.Basic

/-! # Global trace inputs for the simple standard real character identity -/

noncomputable section
set_option autoImplicit false

namespace Langlands.Endoscopy.Real.AMR

universe u a v w b c

/-- The data of one spectral comparison with the tests at infinity fixed.
`P` refers to the distinguished real place. `A` and `S` index the other real
places and all retained finite places, respectively. -/
structure Comparison (P : LocalFormPair.{u}) (A S : Type) where
  auxiliary : A → LocalFormPair.{a}
  finite : S → LocalFormPair.{v}
  x : P.Test
  y : ∀ a, (auxiliary a).Test
  /-- Isolated automorphic classes for the classical group. -/
  I : Type w
  [fintype : Fintype I]
  multiplicity : I → ℕ
  weight : ℚ
  /-- Individual traces on fixed classical representatives of the real transfers. -/
  atTarget : I → ℂ
  atAuxiliary : I → A → ℂ
  atFinite : I → ∀ s, (finite s).Test →ₗ[ℂ] ℂ
  /-- Global twisted trace with the finite tests in `S` variable. -/
  twistedTrace : (∀ s, (finite s).Test) → ℂ
  /-- Global ordinary traces on the corresponding classical tests. -/
  ordinaryTrace : I → (∀ s, (finite s).Test) → ℂ

attribute [instance] Comparison.fintype

namespace Comparison

variable {P : LocalFormPair.{u}} {A S : Type} [Fintype A] [Fintype S]
  (D : Comparison.{u,a,v,w} P A S)

/-- The restricted trace comparison after isolating the spherical character. -/
def Stabilization : Prop :=
  ∀ f, D.twistedTrace f = (D.weight : ℂ) *
    ∑ π, (D.multiplicity π : ℂ) * D.ordinaryTrace π f

/-- The twisted action factors with the chosen local Whittaker normalizations.
At omitted places the reference tests have trace one. -/
def TwistedProduct : Prop :=
  ∀ f, D.twistedTrace f = P.twisted D.x * (∏ a, (D.auxiliary a).twisted (D.y a)) *
    ∏ s, (D.finite s).twisted (f s)

/-- Factorization for each retained classical representation, on the same tests. -/
def OrdinaryProduct : Prop :=
  ∀ π f, D.ordinaryTrace π f = D.atTarget π * (∏ a, D.atAuxiliary π a) *
    ∏ s, D.atFinite π s (f s)

/-- The selected real tests have strictly positive stable values. They need not
be normalized to give the value one on the whole packet. -/
def PositiveTests : Prop :=
  (∃ r : ℝ, 0 < r ∧ P.stable D.x = (r : ℂ)) ∧
  ∀ a, ∃ r : ℝ, 0 < r ∧ (D.auxiliary a).stable (D.y a) = (r : ℂ)

/-- After spectral isolation, the real trace product of each contributing class
is nonnegative. This includes the test at the distinguished place. -/
def RealContributions : Prop :=
  ∀ π, ∃ r : ℝ, 0 ≤ r ∧ D.atTarget π * (∏ a, D.atAuxiliary π a) = (r : ℂ)

/-- Inputs at the level of traces. The two finite character comparisons are
separate from the comparison of global traces and from nonvanishing. -/
structure Inputs : Prop where
  occurs : Nonempty D.I
  positive_weight : 0 < D.weight
  positive_multiplicity : ∀ π, 0 < D.multiplicity π
  stabilization : D.Stabilization
  twisted_product : D.TwistedProduct
  ordinary_product : D.OrdinaryProduct
  classical_finite : ∀ π s, D.atFinite π s = (D.finite s).stable
  twisted_finite : ∀ s, (D.finite s).twisted = (D.finite s).stable
  nonzero_finite : ∀ s, (D.finite s).HasNonzeroTest
  positive_tests : D.PositiveTests
  real_contributions : D.RealContributions

end Comparison

/-- A.6, at one sufficiently large weight. `none` denotes the split place of
induction and the remaining places are Steinberg places, at least one. -/
def LargeInputs (P : LocalFormPair.{u}) : Prop :=
  ∃ (n : ℕ) (D : Comparison.{u,u,v,w} P Empty (Option (Fin (n + 1)))), D.Inputs

/-- Conditional trace argument of Corollary A.4, in the direction of (A.1). -/
def LargeStatement : Prop :=
  ∀ (P : LocalFormPair.{u}) (z : ℂ), P.twisted = z • P.stable → ‖z‖ = 1 →
    LargeInputs.{u,v,w} P → z = 1

/-- A.7. At least one further real place is available. Each has its own
large-weight comparison, proportionality and absolute-value calculation. -/
def GeneralInputs (P : LocalFormPair.{u}) : Prop :=
  ∃ (m n : ℕ) (D : Comparison.{u,a,v,w} P (Fin (m + 1)) (Fin n)), D.Inputs ∧
    ∀ i, LargeInputs.{a,b,c} (D.auxiliary i) ∧
      ∃ z : ℂ, (D.auxiliary i).twisted = z • (D.auxiliary i).stable ∧ ‖z‖ = 1

/-- Conditional descent for Theorem A.5. Neither input package assumes the
real identity at the distinguished place. -/
def DescentStatement : Prop :=
  LargeStatement.{a,b,c} → ∀ (P : LocalFormPair.{u}) (z : ℂ),
    P.twisted = z • P.stable → ‖z‖ = 1 → GeneralInputs.{u,a,v,w,b,c} P → z = 1

/-- Conversion of (A.2) to (A.1) on the same nonzero stable distribution. -/
theorem reciprocal (P : LocalFormPair) (z t : ℂ) (h : P.twisted = z • P.stable)
    (h' : t • P.twisted = P.stable) (hne : P.HasNonzeroTest) : t = z⁻¹ := by
  obtain ⟨x, hx⟩ := hne
  rw [h, smul_smul] at h'
  have he := LinearMap.congr_fun h' x
  rw [LinearMap.smul_apply, smul_eq_mul] at he
  exact eq_inv_of_mul_eq_one_left (mul_right_cancel₀ hx (he.trans (one_mul _).symm))

-- Two real places, with no restriction identifying their parameters or tests.
example (large : LargeStatement.{a,b,c}) (descent : DescentStatement.{u,a,v,w,b,c})
    (P : LocalFormPair.{u}) (z : ℂ) (h : P.twisted = z • P.stable) (hz : ‖z‖ = 1)
    (n : ℕ) (D : Comparison.{u,a,v,w} P (Fin 1) (Fin n)) (hd : D.Inputs)
    (hl : LargeInputs.{a,b,c} (D.auxiliary 0)) (t : ℂ)
    (ht : (D.auxiliary 0).twisted = t • (D.auxiliary 0).stable) (hn : ‖t‖ = 1) :
    z = 1 ∧ t = 1 ∧ P.twisted = P.stable := by
  have hg : GeneralInputs.{u,a,v,w,b,c} P := by
    refine ⟨0, n, D, hd, ?_⟩
    intro i
    rw [Fin.eq_zero i]
    exact ⟨hl, t, ht, hn⟩
  have h1 := descent large P z h hz hg
  exact ⟨h1, large _ t ht hn hl, by rw [h, h1, one_smul]⟩

end Langlands.Endoscopy.Real.AMR
