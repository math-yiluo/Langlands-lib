# Stable orbital matching on families of unramified charts

Module `Langlands.Shimura.Unitary.KottwitzChartStableMatching`. It defines a predicate on an
unramified chart, families of charts, and the matching on a family. Everything here concerns the
local comparison (5.2) of R. E. Kottwitz, *On the λ-adic representations associated to some
simple Shimura varieties*, Invent. Math. 108 (1992), §5, printed pp. 662–663. That comparison is
`KottwitzLocal.StableOrbitalMatchingIdentity` (module `KottwitzStableOrbitalMatching`): the
signed stable orbital integrals of the base-change image `f_j` equal the signed stable twisted
orbital integrals of Kottwitz's test function `φ_j`, at every semisimple element.

The module records the matching as a hypothesis, chart by chart or family by family. A statement
that assumes it at a family of charts then holds wherever the matching is known, whatever the
reason. The matching concerns test data, and every test datum assumes that `K` is unramified at
`p` (`TestDatum.cmUnramified`). At a prime where `K` is ramified there is no test datum, so
`ChartStableOrbitalMatching` holds trivially at every chart there. In the unramified setting of a test datum, the
chart level is hyperspecial (see the next section) and two cases arise. If every place `w` of
`E` above `p` splits in `K`, the local similitude group is the product of `ℚ_p^×` and groups
`GL_n(E_w)`, and the matching is a statement about general linear groups. Otherwise the local
group has nonsplit unramified unitary factors, and the matching is the stable base-change
fundamental lemma for unitary groups. Kottwitz (printed p. 662) attributes the identity at every
semisimple element to L. Clozel, *The fundamental lemma for stable base change*, Duke Math. J.
61 (1990), 255–302, and J.-P. Labesse, *Fonctions élémentaires et lemme fondamental pour le
changement de base stable*, Duke Math. J. 61 (1990), 519–530. This module states neither case.

## Setting

The variables are those of the Kottwitz local modules: a totally real field `E`, a totally
imaginary quadratic extension `K` of `E`, an algebra `A` over `K` that is finite over `ℚ`,
and a second-kind involution `σ` of `A`. For a prime `p`, a chart
`c : UnramifiedChart σ (rationalPrimePlace p) n` (module `KottwitzChart`) identifies the
completions of `A` at the places `w` of `K` above `p` with matrix algebras `M_n(K_w)`, in which
the involution takes the standard antidiagonal form. Its level `c.level` is the subgroup of the
local similitude group `G(ℚ_p)` of the points whose chart matrices and inverse matrices are
integral, that is, whose image lies in `∏_w GL_n(O_w)`. A chart alone does not require `K` to
be unramified at `p`. At a prime where `K` is unramified, the level of a chart is a hyperspecial
level in the sense of `IsHyperspecialLevel` (module `KottwitzChart`, for involutions coming from
`CentralSimpleUnitaryData`). This is Kottwitz's good-prime condition (b) of §1, printed
p. 656, and it is the level used for the matching. Every test datum `D : TestDatum c θ nfun j`
contains the unramifiedness of `K` at `p` (`TestDatum.cmUnramified`).
`θ : ℂ →+* PadicAlgCl p` is an embedding into `ℚ̄_p`, `Φ` a CM-type section with
`hΦ : IsCMSection E K Φ`, and `nfun : (K →+* ℂ) → ℕ` a signature function.

## `ChartStableOrbitalMatching`

`KottwitzLocal.ChartStableOrbitalMatching.{u, v, w, uU} hΦ nfun c θ` is the proposition

`∀ j : ℕ, 0 < j → ∀ (D : TestDatum.{u, v, w, uU} c θ nfun j) (B : SphericalBaseChange hΦ D),
StableOrbitalMatchingIdentity B`.

At the chart `c` and the embedding `θ`, it says that the matching holds for every positive
Frobenius power `j`, every test datum `D` of degree `j` and every spherical base change `B`
for `D`. A test datum fixes the unramified extension of degree `localDegree p θ nfun * j` and
the function `φ_j = D.phi`. `B.fj` is the base-change image of `φ_j`. The universe `uU` is
that of the `p`-adic field of the test datum.

## Families of charts

- `KottwitzLocal.ChartFamily σ n` (an `abbrev`) is the type
  `∀ (p : ℕ) [Fact p.Prime], UnramifiedChart σ (rationalPrimePlace p) n → Prop`. A family is a
  predicate on the unramified charts of rank `n` at every rational prime.
- `ChartFamily.all σ n` is the family of all charts: the predicate is constantly `True`.
- `ChartFamily.IsInfinite 𝒢` says: for every finite set `T` of natural numbers there is a prime
  `p ∉ T` such that `𝒢 p c` holds for every unramified chart `c` at `p`.
- `ChartFamily.isInfinite_all` proves that the family of all charts is infinite. Given `T`,
  `Nat.exists_infinite_primes` supplies a prime larger than every element of `T`.

## `StableOrbitalMatchingOn`

`KottwitzLocal.StableOrbitalMatchingOn.{u, v, w, uU} hΦ nfun 𝒢` is the proposition

`∀ (p : ℕ) [Fact p.Prime] (c : UnramifiedChart σ (rationalPrimePlace p) n), 𝒢 p c →
∀ θ : ℂ →+* PadicAlgCl p, ChartStableOrbitalMatching.{u, v, w, uU} hΦ nfun c θ`.

It says that `StableOrbitalMatchingIdentity B` holds at every chart of the family, for every
`θ`, every `j > 0`, every test datum and every spherical base change.
`stableOrbitalMatchingOn_all_iff` proves that on the family of all charts this is the matching
at every chart and every `θ`. The proof unfolds the definitions.
