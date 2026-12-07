import Langlands.Shimura.Unitary.KottwitzSphericalBaseChangeReduction
import Langlands.Shimura.Unitary.KottwitzGeometricChartProof
import Langlands.Shimura.Unitary.KottwitzFrobeniusExtensionExistence
import Langlands.Shimura.Unitary.KottwitzChartLevelTopologyProof
import Langlands.Shimura.Unitary.KottwitzIwasawaProof
import Langlands.Shimura.Unitary.KottwitzSatakeIsomorphismProof

/-! # Existence of Kottwitz's local test datum and spherical base change

`sphericalBaseChangeExistence` proves `SphericalBaseChangeExistenceStatement`
(module `KottwitzSphericalExistenceStatements`). It applies the reduction
`sphericalBaseChangeExistence_of_inputs` (module `KottwitzSphericalBaseChangeReduction`) to
the proofs of its five inputs:

* `geometricChartExistence` (module `KottwitzGeometricChartProof`),
* `frobeniusExtensionExistence` (module `KottwitzFrobeniusExtensionExistence`),
* `chartLevelTopology` (module `KottwitzChartLevelTopologyProof`),
* `iwasawaExponentsExistence` (module `KottwitzIwasawaProof`),
* `satakeIsomorphism` (module `KottwitzSatakeIsomorphismProof`).

See `KottwitzSphericalBaseChangeExistenceProof.md`.
-/

open NumberField

set_option autoImplicit false

universe u v w uU

namespace Langlands.Shimura.KottwitzLocal

variable {E : Type u} {K : Type v} {A : Type w}
variable [Field E] [NumberField E] [IsTotallyReal E]
variable [Field K] [NumberField K] [IsTotallyComplex K]
variable [Algebra E K] [Algebra.IsQuadraticExtension E K]
variable [Ring A] [Algebra K A] [Algebra E A]
variable [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ K A]
variable (σ : SecondKindInvolution E K A) (n : ℕ)
variable {Φ : (E →+* ℝ) → (K →+* ℂ)} (hΦ : IsCMSection E K Φ)

/-- Assume `0 < n`. Kottwitz's local test datum and a spherical base change `f_j` of its
spherical function exist at every prime `p` unramified in `K`, for every unramified chart of
rank `n`, every embedding `ℂ → ℚ̄_p`, every signature function with `nfun i + nfun ī = n` and
every `j > 0`. -/
theorem sphericalBaseChangeExistence :
    SphericalBaseChangeExistenceStatement.{u, v, w, uU} σ n hΦ :=
  sphericalBaseChangeExistence_of_inputs (σ := σ) (n := n) (hΦ := hΦ)
    (geometricChartExistence σ n) frobeniusExtensionExistence (chartLevelTopology σ n)
    (iwasawaExponentsExistence σ n hΦ) (satakeIsomorphism σ n hΦ)

end Langlands.Shimura.KottwitzLocal
