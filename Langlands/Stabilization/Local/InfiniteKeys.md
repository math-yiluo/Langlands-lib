# Varying the test at one infinite place

Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 2, X.7.7, pp. 1237–1240, isolate a kernel implication (3) and a
sum of local multipliers. `InfiniteKeys.Statement` derives the
archimedean kernel implication by comparing two instances of the
balance with infinite orbital ratios. This variation of the argument
uses the finite key and the ratio identity of `GlobalKeys`, before any
proportionality at infinity. It then obtains the sum in key hypothesis 2
of X.3.5, p. 1165, for the specified global data.

## Two isolations

A `Sample` selects a term of a `KeySum.SumData` at a finite level.
It includes `FiniteKeys.Selection` with its outside unramified condition,
positive distinguished coefficient and nonzero ordinary infinite factors.
For every prescribed test family the paired finite transfer values must
lie in the span of those of global presentations for this expansion.

`Sample.Reads` identifies the ambient, Levi and target point groups of
the real chart with the groups at the infinite place by topological group
isomorphisms respecting the twists. The Levi inclusion and origin agree
with the localized proper Levi map, and the Levi character comes from
the adelic character via the single-place embedding. The projected
point corresponds to the localization of the chosen global class.
The ordinary and changed stable orbital integrals must agree with the
two real transfers for the given input up to one common nonzero factor.
This permits a common change of measure or discriminant convention.

Fix a real row \(p\) and write \(C_p,E_p\) for the two linear forms of
`RealKey`. For \(f\) in the kernel of \(C_p\), `Paired` requires
two samples with the same level, finite family, selected outside class
and finite row, with `GlobalKeys.Coverage` for the finite family.
At one infinite place they read \(g\) and \(g+f\) at \(p\).
At every other infinite place, the two orbital values change by a
common nonzero scalar. The field, level and \(g\) may depend on \(p,f\).
`rows` includes the points with empty matching transversal and the
points admitting such a pair for every input in the kernel.

## Conclusions and scope

The named inputs to `GlobalKeys` and `RealKey` are assumed. On `rows`
one has \(C_p(f)=0\Rightarrow E_p(f)=0\). Density of these rows with
the regularity conditions of `RealKey` gives a unique smooth normalized
stable multiplier on the projected rows.

For a sample admitting readings at every infinite place, assume finite
coverage and these real regularity and density conditions at each place.
There is a unique canonical finite system and a unique canonical
multiplier at each infinite place. For any finite system satisfying the
finite key and any such canonical infinite multipliers, the orbital
ratios equal their respective multipliers. Thus for the selected row
\[
 \sum_{i\in V_{\rm fin}}\epsilon_i(M',\delta_i)
   +\sum_{z\mid\infty}\epsilon_z(M',\delta_z)=0.
\]
The statement is conditional on the indicated globalizations, transfer
readings and supply of tests. It does not construct them for arbitrary
local data.
