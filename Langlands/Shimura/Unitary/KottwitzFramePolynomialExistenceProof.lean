import Langlands.Shimura.Unitary.KottwitzFramePolynomialExistenceReduction
import Langlands.Shimura.Unitary.KottwitzSphericalParameterProof
import Langlands.Shimura.Unitary.KottwitzSphericalBaseChangeExistenceProof

/-! # Existence of the right-frame Kottwitz polynomial over the field of definition

`framePolynomialExistence` proves `FramePolynomialExistenceStatement` (module
`KottwitzSphericalExistenceStatements`). It applies the reduction
`framePolynomialExistence_of_parameter_of_sphericalBaseChange` (module
`KottwitzFramePolynomialExistenceReduction`) to the proofs of its two inputs:

* `KottwitzUnramified.sphericalParameterExistence` (module `KottwitzSphericalParameterProof`),
  the existence of principal-series parameters;
* `sphericalBaseChangeExistence` (module `KottwitzSphericalBaseChangeExistenceProof`), the
  existence of Kottwitz's test data and spherical base changes `f_j`, used at the universe
  `0`.

See `KottwitzFramePolynomialExistenceProof.md`.
-/

open NumberField

set_option autoImplicit false

universe u v w uL uV

namespace Langlands.Shimura.KottwitzLocal

variable {E : Type u} {K : Type v} {A : Type w}
variable [Field E] [NumberField E] [IsTotallyReal E]
variable [Field K] [NumberField K] [IsTotallyComplex K]
variable [Algebra E K] [Algebra.IsQuadraticExtension E K]
variable [Ring A] [Algebra K A] [Algebra E A] [IsScalarTower E K A]
variable [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ K A] [Module.Finite ℚ A]
variable (σ : SecondKindInvolution E K A) (n : ℕ)
variable {Φ : (E →+* ℝ) → (K →+* ℂ)} (hΦ : IsCMSection E K Φ)

/-- Assume `0 < n`. For every prime `p`, unramified chart `c` of rank `n` at `p`, embedding
`θ : ℂ → ℚ̄_p`, signature function with `nfun i + nfun ī = n`, field `L` of characteristic
zero, admissible smooth representation `π` over `L` that is spherical and irreducible over
`L̄ = AlgebraicClosure L`, and square root `s` of `p` in `L̄`, there is a polynomial `P` over
`L` with `IsKottwitzFramePolynomial θ hΦ nfun hconj c π s P`: the image of `P` in `L̄[X]` is
the transported Kottwitz polynomial of a normalized Satake parameter of `π`. -/
theorem framePolynomialExistence :
    FramePolynomialExistenceStatement.{u, v, w, uL, uV} σ n hΦ :=
  framePolynomialExistence_of_parameter_of_sphericalBaseChange σ n hΦ
    (KottwitzUnramified.sphericalParameterExistence σ n)
    (sphericalBaseChangeExistence σ n hΦ :
      SphericalBaseChangeExistenceStatement.{u, v, w, 0} σ n hΦ)

end Langlands.Shimura.KottwitzLocal
