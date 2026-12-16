# Tate's subgroup conditions for the finite local fundamental class

`Langlands.GaloisCohomology.Local.localTateClass` proves
[`LocalTateClassStatement`](TateClass.md). It assumes
[`FiniteInvariantStatement`](FiniteInvariant.md). Let \(E/F\) be finite
Galois inside a separable closure \(K\) of a nonarchimedean local field
\(F\). If \(a\in H^2(\operatorname{Gal}(E/F),E^\times)\) has invariant
\(1/[E:F]\) modulo \(\mathbb Z\), then for every subgroup \(S\) the group
\(H^1(S,E^\times)\) vanishes and the restriction of \(a\) generates
\(H^2(S,E^\times)\) with order \(|S|\). These are the three clauses of
`Tate.IsTateClass` for `unitsRepresentation F E`. The argument allows
positive characteristic and arbitrary ramification.

## Computing the order and the generator

The helper `order_and_generation` takes an injective additive map
\(\varphi\colon A\to\mathbb Q/\mathbb Z\) whose values are killed by a
positive integer \(n\). It restricts the codomain to `denominatorSubgroup n`
and composes with the inverse of `denominatorEquiv n hn` to obtain an
injection \(g\colon A\to\mathbb Z/n\mathbb Z\). By `denominatorEquiv_one`,
if \(\varphi(a)=1/n\) modulo \(\mathbb Z\), then \(g(a)=1\). Injectivity
and `ZMod.addOrderOf_one` give \(\operatorname{ord}(a)=n\). For any \(x\),
`ZMod.intCast_surjective` gives an integer \(k\) representing \(g(x)\).
Then \(g(x)=g(ka)\), so \(x=ka\). This includes \(n=1\).

## Restriction to an intermediate field

For any intermediate field \(L\), `restricted_fundamental_class` installs
the spectral local-field structure from `LocalField.FiniteExtension` on
\(L\). The lemmas `spectralFiniteExtension_valuativeExtension` and
`spectralFiniteExtension_algebraMap_continuous` supply compatibility of
the valuation and continuity of \(F\to L\). The same \(K\) is a separable
closure of \(L\) because it is separably closed and separability of \(K/F\)
passes to \(K/L\).

Apply the finite invariant hypothesis over \(L\) for injectivity and the
annihilation of the image by \(n=[E:L]\). Its restriction formula over
\(F\), followed by `Module.finrank_mul_finrank`, gives
\[
  \operatorname{inv}_{L}(\operatorname{res} a)
    = [L:F]\cdot \operatorname{inv}_{F}(a)
    = \frac{[L:F]}{[L:F][E:L]} = \frac{1}{[E:L]} \pmod{\mathbb Z}.
\]
Lean performs the cancellation in \(\mathbb Q\) before applying
`rationalClass`. The helper now gives the order and generation in
\(H^2(\operatorname{Gal}(E/L),E^\times)\).

## Returning to the given subgroup

Take \(L=E^S\). The lemmas `relativeGaloisSubgroup_intermediateField` and
`IntermediateField.fixingSubgroup_fixedField` identify the image of
\(\operatorname{Gal}(E/L)\) under restriction of scalars with \(S\).
The proof uses `relativeSubgroupCohomologyIso` in degrees one and two,
keeping the same units and action. In degree one, finite Hilbert 90
(`finiteRelativeH1Vanishing L E`) gives a subsingleton. The inverse
isomorphism transfers this property to the subgroup, and
`ModuleCat.isZero_iff_subsingleton` gives the zero-object assertion.

In degree two, `relativeRestriction_comp_subgroupCohomologyIso` identifies
the image of the restricted relative class with ordinary restriction along
`S.subtype`. The additive equivalence preserves order, and
`IsGalois.card_aut_eq_finrank` with `relativeGaloisSubgroupEquiv` identifies
\([E:L]\) with \(|S|\). Finally, take a preimage of each subgroup class
under the equivalence and transport its expression as an integer multiple
using `map_zsmul`.
