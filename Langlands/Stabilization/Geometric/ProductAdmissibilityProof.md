# Proof of the admissibility of products at large sets of places

The module proves `productAdmissibility : ProductAdmissibilityStatement`, the statement
of the module `Langlands.Stabilization.Geometric.ProductAdmissibility`. It follows the
remark of J. Arthur, *A stable trace formula I. General expansions* (2002), p. 28, that
the finite set `S` has to be large in a sense that depends on the semisimple part of the
element. The threshold found below depends only on the Weyl tuples of the semisimple
class of `γ` (or of the classes in the transfer row of `δ`) at the places of `V`, so it
is uniform in `k` and `ℓ`.

## Arithmetic

* `restrictTuple h t` restricts a polynomial tuple on `S` to `V ⊆ S`.
* `finite_valuation_ne_one`: a nonzero `a ∈ F` has valuation `1` at all but
  finitely many finite places. The set of places with `v(a) ≠ 1` lies in the union
  of the supports (Mathlib's `IsDedekindDomain.HeightOneSpectrum.Support`) of `a`
  and `a⁻¹`. Both supports are finite, and `v(a) < 1` gives `v(a⁻¹) > 1`
  (`Valuation.one_lt_val_iff`).
* `eventually_admissible_of_restrict`: assume `V` contains the archimedean places
  and `T` is a finite set of tuples on `V`. Then for all large `S`, every set `C`
  of tuples on `S` that does not contain `0`, and whose restrictions to `V` lie in
  `T`, is admissible. Proof: `localizePolynomial F V` is injective
  (`localizePolynomial_injective`), so the nonzero global polynomials `p` with
  `localizePolynomial F V p ∈ T` form a finite set `P`. Let `B` be the finite set
  of finite places where the trailing coefficient of some `p ∈ P` is not a unit.
  Take `S ⊇ V ∪ B`. A global polynomial `p` with `localizePolynomial F S p ∈ C` is
  nonzero because `0 ∉ C`. Its localization at `V` is the restriction of an
  element of `C`, so `p ∈ P`. Hence its trailing coefficient is a unit at every
  finite place outside `S`. The archimedean places lie in `V ⊆ S`.

## Points

* `weylTuple_ne_zero`: a Weyl tuple on a set containing a place is nonzero. Its
  component there is the image under a ring isomorphism of a monic polynomial
  (`weylPolynomial_monic`).
* `restrictTuple_weylTuple`: the restriction to `V` of the Weyl tuple of a point
  on `S` is the Weyl tuple of the restricted point (definitional).
* `eventually_admissibleSet`: assume `V` contains the archimedean places and the
  Weyl tuples of a set `X` of points on `V` form a finite set. Then for all large
  `S`, every set of points on `S` whose restrictions to `V` lie in `X` is
  admissible. This is `eventually_admissible_of_restrict` applied to the image
  under `weylTuple S`, with `weylTuple_ne_zero` for `0 ∉ C`.
* `DistributionBasis.weylFinite_semisimplePart`: under `WeylFinite`, the Weyl
  tuples of `D.semisimplePart δ` form a finite set. This set is a union over the
  finite support of the transfer row of `δ`.

## The theorem

For `γ ∈ L.ΓE`, apply `eventually_admissibleSet` to the semisimple class of `γ`
(archimedean places from `A.T.arch`, finiteness from `A.D.WeylFinite`). For each
proper Levi subgroup `M_j`, apply it to the class of every `μ` in the finite
support of `(L.levi j).resΓ γ` (the first restriction law). Combine these with
`Filter.eventually_all_finite` and, over the finite index type of `L`,
`Filter.eventually_all`. At a large `S` the hypothesis `ProductSupport` of
`(X S h).full`, or of `(X S h).sub j`, puts the restrictions of the points of
the class of each product in the required set. Admissibility then follows for
every `k`, whether or not the product lies in `Γ^E_ell`. For `δ ∈ L.ΔE` the same
argument applies to `A.D.semisimplePart δ`, using
`DistributionBasis.weylFinite_semisimplePart` and the second part of
`ProductSupport`.

The proof uses only the standard axioms `propext`, `Classical.choice` and
`Quot.sound`.
