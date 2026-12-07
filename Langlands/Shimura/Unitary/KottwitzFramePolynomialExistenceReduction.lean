import Langlands.Shimura.Unitary.KottwitzSphericalExistenceStatements
import Langlands.Shimura.Unitary.KottwitzSphericalParameterStatement
import Langlands.Shimura.Unitary.KottwitzSphericalTraceParameter
import Langlands.Shimura.Unitary.KottwitzFrobeniusPlaces
import Langlands.Shimura.PEL.RightFrame.HarrisTaylorCMKottwitzHeckeTraceInputs

/-! # The right-frame Kottwitz polynomial over the field of definition, from its two inputs

`framePolynomialExistence_of_parameter_of_sphericalBaseChange` derives
`KottwitzLocal.FramePolynomialExistenceStatement` from the existence of principal-series
parameters (`KottwitzUnramified.SphericalParameterExistenceStatement`) and the existence of
Kottwitz's test functions `f_j` (`KottwitzLocal.SphericalBaseChangeExistenceStatement`). See
`KottwitzFramePolynomialExistenceReduction.md`.
-/

noncomputable section

open NumberField

set_option autoImplicit false

universe u v w uU uL uV

namespace Langlands.Shimura.KottwitzLocal

open KottwitzUnramified KottwitzDual Langlands.Cohomology.Weights

variable {E : Type u} {K : Type v} {A : Type w}
variable [Field E] [NumberField E] [IsTotallyReal E]
variable [Field K] [NumberField K] [IsTotallyComplex K]
variable [Algebra E K] [Algebra.IsQuadraticExtension E K]
variable [Ring A] [Algebra K A] [Algebra E A] [IsScalarTower E K A]
variable [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ K A] [Module.Finite ℚ A]
variable (σ : SecondKindInvolution E K A) (n : ℕ)
variable {Φ : (E →+* ℝ) → (K →+* ℂ)} (hΦ : IsCMSection E K Φ)

/-- The existence of principal-series parameters with values in `L̄` and the existence of the
spherical base changes `f_j` for all `j > 0` give, for every admissible representation that is
spherical and irreducible over `L̄`, a right-frame Kottwitz polynomial with coefficients in `L`. -/
theorem framePolynomialExistence_of_parameter_of_sphericalBaseChange
    (hpar : SphericalParameterExistenceStatement.{u, v, w, uL, uV, uL} σ n)
    (hbc : SphericalBaseChangeExistenceStatement.{u, v, w, uU} σ n hΦ) :
    FramePolynomialExistenceStatement.{u, v, w, uL, uV} σ n hΦ := by
  intro hn p _ c θ nfun hconj L _ _ π hπ hsph s
  obtain ⟨ξ, hξ⟩ := hpar hn (rationalPrimePlace p) c L (AlgebraicClosure L) π hπ hsph
  obtain ⟨t, ht⟩ := exists_isNormalizedLift (embeddingCochar_injective p θ hΦ n) s ξ
  let Q := kottwitzFramePolynomialOf θ hΦ nfun hconj s.1 t
  have hQ : Q.Monic := kottwitzFrameCharpoly_monic _ _ _ _ _ _ _
  have h0 : Q.eval 0 ≠ 0 := kottwitzFrameCharpoly_eval_zero_ne_zero _ _ _ _ _ _ _
  have hrange : ∀ k ≥ 1, rootPowerSum Q k ∈ Set.range (algebraMap L (AlgebraicClosure L)) := by
    intro k hk
    obtain ⟨D, ⟨B⟩⟩ := hbc hn p hsph.1 c θ nfun hconj k hk
    exact ⟨_, sphericalHeckeTrace_eq_rootPowerSum_framePolynomialOf hΦ B hconj hsph.1 π hπ ξ hξ
      s t ht⟩
  obtain ⟨P, hP, -⟩ :=
    PEL.HarrisTaylorCMWeilLevel.RightFrame.exists_polynomial_map_eq_of_eventual_rootPowerSum_mem_range
      Q hQ (IsAlgClosed.splits Q) h0 hrange
  exact ⟨P, ξ, t, hξ, ht, hP⟩

end Langlands.Shimura.KottwitzLocal
