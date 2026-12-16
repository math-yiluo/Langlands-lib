# Reduction to normalized comparisons with two integral tests

`kpIntegralComparisonReduction` proves the implication from
`KPIntegralComparisonsStatement` to `KPSquareIntegrableLiftExistenceStatement`.
This is an internal reduction motivated by the two uses of the product identity
in Flicker and Kazhdan, *Metaplectic correspondence*, §20, pp. 86–87.
The normalized comparison is a hypothesis of this result.

## Comparison hypothesis

Take a totally complex number field containing a primitive root of order $n$,
with $n>1$, rank $m+1>1$, adelic cover data `C` and a distinguished finite
place $w$. In `C.IntegralComparisons w`, the varying places are distinct,
include at least one place different from $w$, and contain every place other
than $w$ where $n$ is a nonunit. The place $w$ may be included or omitted.
The components are square-integrable with scalar character trivial on the
scalar roots, and away from $w$ they are supercuspidal with trivial scalar
character. Two more distinct tame places outside this set and away from $w$
carry supercuspidal components with trivial scalar character and fixed tests
satisfying `KPTracePlace.IntegralPair`.

`KPTracePlace.HasAuxiliaryComparison` asks for one summable product identity
for all matching tests at the varying places, with the two fixed tests held
constant. Its linear side uses normalized traces, allowing independent
smooth unitary determinant twists trivial on the scalar roots at the varying
places. Its covering side uses natural multiplicities. The models, index
set, multiplicities and terms may differ between applications.

## Proof

The nonunit places form a finite set by the product formula's finite support
property `KTheory.eventually_adicAbv_eq_one`. Remove $w$ and adjoin a place
different from $w$ to ensure nonemptiness. Choose supercuspidal components
with trivial scalar character there by `exists_trivial_component`. Use the
comparison hypothesis on this family and again on the family enlarged by
the given component at $w$. Each time, `integralAuxiliary` supplies the two
additional places and tests. The lemma `KPTracePlace.removeAuxiliary` absorbs
their integral trace ratios into the multiplicities and removes the twists.
The two resulting identities give `C.Paired` via the option type indexing
the enlarged family.

The given representation at $w$ has a smooth model by admissibility. Using
that model with the trivial determinant twist gives `C.Realizes w`.
Finally `kpAdelicComparisonReduction` gives the claimed implication.
