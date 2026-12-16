# Tate–Nakayama with free integral coefficients

`Langlands.Tate.FreeTensorCupStatement` states the following specialization
of Serre, *Local Fields* (1979), Chapter IX, §8, Theorem 14, p. 149.

Let \(G\) be a finite group, \(A,D\) integral \(G\)-modules and
\(a\in H^2(G,A)\). Suppose that for every subgroup \(S\le G\),
\(H^1(S,A)=0\) and the restriction of \(a\) generates \(H^2(S,A)\)
with order \(|S|\). Suppose \(D\) is free as an abelian group. Then for
every integer \(n\), left cup product gives a bijection
\[
  a\smile - \colon \widehat H^n(G,D)
    \longrightarrow \widehat H^{2+n}(G,A\otimes_{\mathbb Z}D).
\]

`IsTateClass` expresses vanishing by `IsZero` and the second condition by
`addOrderOf` together with generation by integral multiples. These are the
conditions in `Langlands.ProfiniteCohomology.ClassFormation.tate_hypotheses`.
Restriction uses `groupCohomology.map` along the subgroup inclusion with
identity coefficient map. The statement uses the lifted integers
`IntegralScalar` in the universe of \(G\). The free module hypothesis is on
the underlying module and allows a nontrivial action.

`tensorH2Cup` carries the ordinary class to Tate degree two by the inverse
of `TateCohomology.isoGroupCohomology` and uses `tensorCup` in the indicated
order. In degree \(-1\) this places field units in the first tensor factor
and cocharacters in the second when \(A\) is the multiplicative group of
a splitting field and \(D\) is the cocharacter lattice.

Serre requires the cohomological conditions on a Sylow subgroup for each
prime and asks that \(\operatorname{Tor}_1^{\mathbb Z}(A,D)=0\). The
hypotheses here imply both requirements since every Sylow subgroup is
included and a free module is flat. Of Serre's conclusions over all
subgroups, the statement takes the one for \(G\) itself. This module
states the proposition and defines the map.
