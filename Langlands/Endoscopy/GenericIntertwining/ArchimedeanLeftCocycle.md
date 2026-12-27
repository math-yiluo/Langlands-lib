# Normalized left translation on smooth induced sections over ℝ and ℂ

This module states the left translation identity of AGIKMS, *Local
intertwining relations and co-tempered A-packets of classical groups*,
arXiv:2410.13504v3, Appendix A.6, Lemma A.6.1 (p. 151, proof pp. 151–156;
`agikms-2410-13504-v3-pdf`, SHA-256
`7aef44234d64dd4ba0099989d20ad945b4d692287da4d29cff289862b2945b23`),
for smooth normalized induction of a real reductive group, in the model of
`SmoothModel` (module `ArchimedeanModels`). It is the archimedean
counterpart of `LeftCocycleFromFactorsStatement`, which uses the same
scalar data for locally compact nonarchimedean groups.

## The paper's operator

In the paper $\ell(w_1,\pi_\lambda)=\lambda(w_1)^{-1}\,
\epsilon(1/2,\pi_\lambda,\rho^\vee_{w_1^{-1}P_2|P_1},\psi_F)\,L(\tilde w_1)$
with $L(\tilde w_1)f(g)=f(\tilde w_1^{-1}g)$, and Lemma A.6.1 asserts
$\ell(w_2w_1,\pi_\lambda)=\ell(w_2,w_1\pi_\lambda)\circ\ell(w_1,\pi_\lambda)$.

## Definitions

The Library's smooth sections are right equivariant; under $g\mapsto g^{-1}$
the paper's $L(\tilde w)$ becomes `WeylLift.left`, $F\mapsto F(\,\cdot\,\tilde w)$,
from `Ind P σ ν` to `Ind Q (w.act σ) (w.parameter ν)`. It is defined for a
lift `w : WeylLift P Q` that `Carries` the parabolic.

* `WeylLift.normalizedLeft w σ ν hw κ` is $\kappa\cdot L(\tilde w)$ for a
  complex scalar $\kappa$; `normalizedLeft_apply` evaluates it.
* `SameAction a b w σ` says that the zero Levi of the third parabolic acts in
  the same way through `b.act (a.act σ)` and through `w.act σ`.
* `Product.cast p σ ν hσ`, for a `Product a b w` and `hσ : SameAction a b w σ`,
  is the identity on sections from
  `Ind S (b.act (a.act σ)) (b.parameter (a.parameter ν))` to
  `Ind S (w.act σ) (w.parameter ν)` (`Product.cast_apply`). The two exponents
  agree by `Product.split_eq`.
* `p.LeftCocycle σ ν ha hb hw κ₁ κ₂ κ` asserts `SameAction a b w σ`
  together with the equality of intertwining operators
  $\ell_w = \mathrm{cast}\circ\ell_b\circ\ell_a$, for
  $\ell_a=\kappa_1L(\tilde a)$,
  $\ell_b=\kappa_2L(\tilde b)$ on `Ind Q (a.act σ) (a.parameter ν)` and
  $\ell_w=\kappa L(\tilde w)$. The cast implements the paper's identification
  of the two targets by the identity.

## The statement

`ArchimedeanLeftCocycleStatement` takes lifts $a,b,w$ that carry their
parabolics, a `Product a b w` $p$, a Hilbert representation $\sigma$ of the
zero Levi of the first parabolic and an arbitrary exponent $\nu$ in the
complex dual of its split part. Writing $z$ for `p.z`, the product
convention is $\tilde w=\tilde b\,\tilde a\,z$ with $z$ in the first zero
Levi. Let `A` and `C` be root factors and a determinant comparison of
`LiftScalar` with `Compatible A C`, let $\chi$ be the character of `C` and
$x$ its specified element. Supply a map $e$ from the cocharacter group $X$ to
the first zero Levi, modeling evaluation of the split central cocharacters at
$-1$, with $z^{-1}=e(x)$ and $\sigma(e(y))v=\chi(y)v$ for all $y\in X$ and all
vectors $v$. The conclusion is
`p.LeftCocycle σ ν ha hb hw A.first A.second A.direct`.

The hypothesis $e(x)^2=1$ of `LeftCocycleFromFactorsStatement` does not
appear here: with $\tilde w=\tilde b\tilde a z$, right equivariance gives
$F(g\tilde w)=\sigma(z^{-1}) F(g\tilde b\tilde a)$, so the scalar identity
needed is precisely $\kappa_1\kappa_2=\kappa\chi(x)$.

## Scope

The scalars are the multipliers `A.first`, `A.second`, `A.direct` of
`LiftScalar.Factors`. Identifying them with the paper's
$\lambda(w)^{-1}\epsilon(1/2,\ldots)$ for a classical group over ℝ or ℂ,
identifying $e$ geometrically and verifying the central action are separate
inputs. The statement concerns only the translation part of the normalized
operator and says nothing about the integral operators
$R_{w^{-1}P_2|P_1}$.
