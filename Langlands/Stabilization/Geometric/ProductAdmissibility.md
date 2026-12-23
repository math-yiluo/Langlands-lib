# Admissibility of products at large sets of places

Source: J. Arthur, *A stable trace formula I. General expansions* (2002), §1,
pp. 15–17 (admissible sets and the generalized Weyl discriminant); §2, (2.8) and
the products `γ × k` (pp. 31–32); §8, (8.4)–(8.7) (pp. 108–109); §10,
Proposition 10.3 and Corollary 10.4 (pp. 137–141).

## Setting

Arthur's coefficients on a finite set of places `V` are expressed through
elliptic coefficients on a larger finite set `S ⊇ V`. They are evaluated at products
`γ × k` of a basis element `γ` on `V` with a bounded class `k` of `G^V_S`, and at the
stable analogues `δ × ℓ`. Arthur treats each product as a single basis element on
`S`. The module `UnramifiedEllipticCoefficients` records this convention as
`UnramifiedProduct.Indexed.product` and `UnramifiedProduct.Indexed.productE`.
Arthur requires `S` to be large in a sense that depends on the semisimple part of
the element (STF I, p. 28 and Lemma 2.1). In the Library this condition is admissibility:
`DistributionBasis.admissibleΓ` and `DistributionBasis.admissibleΔE` (module
`AdmissibleTests`) ask that the Weyl tuples `GlobalKGroup.weylTuple S` of the
points of the relevant semisimple classes form an admissible set in the sense of
`Admissible` (module `Admissibility`). Every global polynomial in that set that is
integral outside `S` must have a trailing coefficient, the generalized Weyl
discriminant, that is a unit outside `S`.

## Definitions

* `DistributionBasis.WeylFinite D`: for every invariant basis element `γ` of `D`,
  the points of the semisimple class `D.semisimple γ` have only finitely many Weyl
  tuples. This is a hypothesis of the statement; the module does not derive it.
  It holds when the Weyl tuple is constant on each semisimple class. That is the
  case for a class of conjugates of central translates of one element, since the
  adjoint characteristic polynomial is invariant under conjugation
  (`weylPolynomial_conj`) and under central translation.
* `CoefficientCase.Enlargement.ProductSupport Y` for an enlargement
  `Y : A.Enlargement S`: the semisimple class of `γ × k` is `γ_s × k_s` at the
  places of `V`. Every point of the semisimple class of `Y.I.product γ k`
  restricts (`GlobalKGroup.restrictPoints`) to a point of the semisimple class of
  `γ`. Every point of a semisimple class in the transfer row of
  `Y.I.productE δ l` (`DistributionBasis.semisimplePart`) restricts to a point of
  a semisimple class in the transfer row of `δ`.

## Statement

`ProductAdmissibilityStatement`: let `A` be a coefficient case and
`L : OrbitalLevis A` the proper Levi subgroups containing a minimal Levi
subgroup. Let `X S h : L.Level S` (module `InvariantLevel`) be the data for `G`
(`full`) and for each proper Levi subgroup (`sub j`) at every finite set `S ⊇ V`.
Assume

* the restriction laws `LeviInduction.RestrictionLaws` of each proper Levi
  subgroup (only the finiteness of the support of `γ ↦ γ_M` is used);
* `A.D.WeylFinite` and `(L.levi j).M.D.WeylFinite` for every `j`;
* for all sufficiently large `S`, `ProductSupport` for `(X S h).full` and for
  every `(X S h).sub j`.

Then:

* for each `γ ∈ Γ^E(G,V,ζ)` (`L.ΓE`) and all sufficiently large `S`, every
  product `γ × k` in `Γ^E_ell(G,S,ζ)` is admissible, and for every proper Levi
  subgroup `M_j` and every `μ` with nonzero coordinate in the restriction `γ_{M_j}`
  (`LeviInduction.resΓ`), every product `μ × k` in `Γ^E_ell(M_j,S,ζ)` is
  admissible;
* for each `δ ∈ Δ^E(G,V,ζ)` (`L.ΔE`) and all sufficiently large `S`, every
  product `δ × ℓ` in `Δ^E_ell(G,S,ζ)` is admissible.

"Sufficiently large" means for all `S` in a filter set of `atTop` on finite sets of
places, with the threshold depending on `γ` or `δ` but not on `k` or `ℓ`. These are
the large-`S` hypotheses on products in `OrbitalComparisonOfEllipticStatement`
(module `EndoscopicLevel`).

## Why it holds

The Weyl tuple of a point on `S` restricts at `V` to the Weyl tuple of its
restriction. Under `ProductSupport`, the restrictions to `V` of the Weyl tuples of
the semisimple class of `γ × k` therefore lie in the finite set of Weyl tuples of
the class of `γ`. That finite set does not depend on `k`. Localization of global
polynomials at `V` is injective, because `V` contains the archimedean places. So
only finitely many nonzero global polynomials can occur, and each trailing
coefficient is a unit at all but finitely many finite places. Any `S` containing
`V` and these finitely many places makes every such product admissible. For
`δ × ℓ` the same argument applies to the finite union over the transfer row of `δ`.
The finiteness of the restriction `γ_M` gives a common threshold for the Levi
subgroups.
