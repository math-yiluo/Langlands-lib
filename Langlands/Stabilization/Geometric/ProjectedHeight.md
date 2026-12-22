# Compact sets of projected heights at finite places

Arthur, *A stable trace formula III. Proof of the main theorems*,
§2, pp. 23–25 and §3, pp. 28 and 39–40, singles out the finite places
where the relative height map is an isomorphism. The following derived
estimate explains how this condition controls the exceptional factor
in a product of almost compact and compact tests.

## Heights of local points

`RealCharacterDual` is the real dual of the rational characters with
the topology of pointwise convergence. Its underlying vector space is
the `HeightSpace` used in `RelativePlaces`. For a connected reductive
group, `rationalCharacterLattice` gives a finite integral basis of its
characters. Evaluation on the basis is injective, proving
`finiteDimensional_height`.

On the points of a group over a nonarchimedean local field,
`padicHeight` is `Endoscopy.localHeight` written additively. Each
coordinate is \(-\log(q)\) times the integral character valuation,
where \(q\) is the residue cardinality, by
`Plancherel.rationalNormLogarithm_eq_intValuation`. In a compact set,
each coordinate therefore takes finitely many values. `finite_padicHeight`
uses the finite product of these sets and injectivity of evaluation.

## Joint control

For a group morphism \(i:M\to G\) over \(F\) and a field extension \(k/F\),
let \(P\) be the map of Levi heights from \(k\) to \(F\).
Let \(p\) be a further linear projection into a finite dimensional
Hausdorff real topological vector space, injective on \(\mathfrak a_M^G\).
`jointHeight` combines \(pP\) with the local ambient restriction
\(R:\mathfrak a_{M_k}\to\mathfrak a_{G_k}\).
If `projectRelative` is injective, so is this pair. Indeed a kernel
element lies in \(\ker R\), on which \(P\) maps injectively into
\(\mathfrak a_M^G\). A linear left inverse of the pair is continuous
by finite dimensionality. For connected reductive local groups,
`finite_jointHeight` now gives only finitely many possible local point
heights when both components lie in prescribed compact sets.

## Consequence for representatives

`heightSupport_projected` assumes a centrally equivariant function with
compact closed support on each local height fibre. Suppose \(pP\) kills
the heights of the central subgroup and each point of the closed support
can be translated by that subgroup to have ambient height in one fixed
compact set. Translation preserves closed support by equivariance. Over
a compact set of projected heights the translates therefore lie in a
finite union of compact slices. This proves the estimate modulo the
centre in `heightSupport`, with height \(pP\) applied to `padicHeight`.
The ambient bound is an explicit hypothesis about representatives.

`heightSupport_semisimple` treats a number field, a semisimple ambient
group and trivial central data. For a finite place in `geometricPlaces`,
the projection \(P\) alone suffices. The local ambient rational character
group is trivial by semisimplicity after field extension. Take \(p\) to
be the identity and the ambient compact set to be \(\{0\}\).
No bound on the support in ambient directions is needed in this case.
The comparison with the adelic norm and the construction of the local
orbital representatives are separate from these estimates.
