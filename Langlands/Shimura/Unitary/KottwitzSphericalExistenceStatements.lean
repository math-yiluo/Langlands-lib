import Langlands.Shimura.Unitary.KottwitzSphericalTrace

/-! # Existence of Kottwitz's local test datum and of the right-frame Kottwitz polynomial

Two existence statements for a chart of positive rank `n` at an unramified prime `p` of the
local Harris similitude group, used in Kottwitz, *On the λ-adic representations associated to
some simple Shimura varieties*, Invent. Math. 108 (1992), §5, printed pp. 661–663:

* `SphericalBaseChangeExistenceStatement`: for every `j > 0` there are a test datum
  `TestDatum c θ nfun j` (a geometric chart over `ℚ̄_p`, an unramified extension of degree
  `localDegree p θ nfun * j` with its Frobenius, and a Hodge representative) and a spherical
  base change `SphericalBaseChange hΦ D` for it. Its function `fj` is Kottwitz's `f_j`.
* `FramePolynomialExistenceStatement`: an admissible representation which is spherical and
  irreducible over `L̄` has a right-frame Kottwitz polynomial `IsKottwitzFramePolynomial` with
  coefficients in its field of definition `L`.

See `KottwitzSphericalExistenceStatements.md`.
-/

noncomputable section

open NumberField

set_option autoImplicit false

universe u v w uU uL uV

namespace Langlands.Shimura.KottwitzLocal

open KottwitzUnramified KottwitzDual

variable {E : Type u} {K : Type v} {A : Type w}
variable [Field E] [NumberField E] [IsTotallyReal E]
variable [Field K] [NumberField K] [IsTotallyComplex K]
variable [Algebra E K] [Algebra.IsQuadraticExtension E K]
variable [Ring A] [Algebra K A] [Algebra E A] [IsScalarTower E K A]
variable [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ K A] [Module.Finite ℚ A]
variable (σ : SecondKindInvolution E K A) (n : ℕ)
variable {Φ : (E →+* ℝ) → (K →+* ℂ)} (hΦ : IsCMSection E K Φ)

/-- **Existence of Kottwitz's local test function** (Kottwitz 1992, §5, printed p. 662, the
functions `φ_j` and `f_j`; Kottwitz, *Shimura varieties and twisted orbital integrals*,
Math. Ann. 269 (1984), §2). Let `0 < n`. At a prime `p` unramified in `K`, for every
unramified chart `c`, every `θ : ℂ → ℚ̄_p`, every signature function `nfun` with
`nfun i + nfun (ī) = n` and every `j > 0`, there are a test datum `D : TestDatum c θ nfun j`
and a spherical base change `SphericalBaseChange hΦ D`. -/
def SphericalBaseChangeExistenceStatement : Prop :=
  0 < n → ∀ (p : ℕ) [Fact p.Prime], IsUnramifiedAt (rationalPrimePlace p) K →
    ∀ (c : UnramifiedChart σ (rationalPrimePlace p) n) (θ : ℂ →+* PadicAlgCl p)
      (nfun : (K →+* ℂ) → ℕ), (∀ i, nfun i + nfun (ComplexEmbedding.conjugate i) = n) →
      ∀ j : ℕ, 0 < j →
        ∃ D : TestDatum.{u, v, w, uU} c θ nfun j, Nonempty (SphericalBaseChange hΦ D)

/-- **Existence of the right-frame Kottwitz polynomial over the field of definition.** Let
`0 < n`. At a prime `p` and an unramified chart `c`, let `π` be an admissible representation
of `G(ℚ_p)` over a field `L` of characteristic zero which is spherical for the chart level and
irreducible over `L̄` (`UnramifiedChart.IsSphericalIrreducible`). For every square root `s`
of `p` in `L̄` there is a polynomial `P` over `L` with
`IsKottwitzFramePolynomial θ hΦ nfun hconj c π s P`: the image of `P` in `L̄[X]` is the
transported Kottwitz polynomial of a normalized Satake parameter of `π`.

The Satake parameter exists because `L̄ ⊗ π` is a subquotient of an unramified principal series
(Cartier, *Representations of p-adic groups: a survey*, Corvallis Part I (1979), §4.3–4.4,
Theorems 4.2 and 4.3 and property (d) of the spherical principal series, printed
pp. 150–152). The coefficients of `P` lie in `L` because the root power sums of `P` are
traces of Hecke operators with rational coefficients on `π^{K_p}` (Kottwitz 1992, §5, printed
pp. 662–663). -/
def FramePolynomialExistenceStatement : Prop :=
  0 < n → ∀ (p : ℕ) [Fact p.Prime] (c : UnramifiedChart σ (rationalPrimePlace p) n)
    (θ : ℂ →+* PadicAlgCl p) (nfun : (K →+* ℂ) → ℕ)
    (hconj : ∀ i, nfun i + nfun (ComplexEmbedding.conjugate i) = n)
    (L : Type uL) [Field L] [CharZero L]
    (π : SmoothRep.{uL, w, uV} L (LocalPoints σ (rationalPrimePlace p))),
    π.IsAdmissible → c.IsSphericalIrreducible (AlgebraicClosure L) π →
    ∀ s : SqrtPrime (rationalPrimePlace p) (AlgebraicClosure L),
      ∃ P : Polynomial L, IsKottwitzFramePolynomial θ hΦ nfun hconj c π s P

end Langlands.Shimura.KottwitzLocal
