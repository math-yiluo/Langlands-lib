# Character orders on Kottwitz representatives

Let \(G\) be a connected reductive group over a nonarchimedean local field
\(F\), and let \(A\hookrightarrow G\) be a maximal torus over \(F\). Write
\(K=F^{\mathrm{sep}}\), \(U=F^{\mathrm{nr}}\) inside \(K\), and
\(I=\operatorname{Gal}(K/U)\). The map `project` sends a geometric
cocharacter of \(A\) to \(\pi_1(G)\) by dividing out the simply connected
cocharacter image and applying the canonical comparison of presentations.

`character_order` takes \(g\in G(F)\) and a cocharacter \(\nu\) whose image
in \(\pi_1(G)_I\) is the underlying class of the rational Kottwitz invariant
of \(g\). For every \(F\)-character \(\chi\) it proves
\[
  \langle (\chi|_A)_K,\nu\rangle = \operatorname{ord}_F(\chi(g)).
\]
Here a uniformizer has order \(1\). The sign for heights enters later.

## Proof

First consider a split torus \(T\). In `split_order` the splitting field
in the torus norm law is the bottom intermediate field of \(K/U\).
Its automorphism group has order one, so `normLaw_pow_card` gives the
class of the extended split valuation itself. Pairing with a character
defined over \(F\) is fixed by inertia and hence factors through the
coinvariants. Applying this functional removes the choice of cocharacter
representative. Compatibility with extension of scalars and
`splitValuation_pairing` give the order of the character value over the
bottom field.

To compare normalizations, `valuation_bot` pulls that integer valuation
back to \(U\). The pullback is surjective since the bottom field is
isomorphic to \(U\). It is equivalent to the normalized valuation of \(U\)
by the extension property of the intermediate valuation. Uniqueness of
surjective integer normalization gives equality. On \(F\) this is the
given normalized valuation by `MaximalUnramified.valuation_base`.

For a homomorphism \(p:G\to T\) to a torus, `project_map` computes the
induced map on the class of \(\nu\). Compatibility of the fundamental
group map with comparison lets us use \(A\) as the source presentation.
The torus target formula followed by the torus comparison then gives
the composite of \(\nu\) with the base change of \(p|_A\).

Finally apply rational Kottwitz functoriality to \(p=\chi\) with target
\(\mathbf G_m\). The comparison on inertia coinvariants and `project_map`
identify the cocharacter to use in `split_order`. Evaluation against the
identity character of \(\mathbf G_m\) gives the displayed formula.

This calculation derives the order formula from the Library's torus
norm law, comparison maps and reductive Kottwitz functoriality. For the
valuation and height conventions see [the chart image statement](FacetChartHeightImage.md).
