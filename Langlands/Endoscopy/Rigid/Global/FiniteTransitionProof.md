# Compatibility of the distinguished finite classes

`finiteTransition` proves `FiniteTransitionStatement`, the finite transition
in Kaletha, *Global rigid inner forms and multiplicities of discrete
automorphic representations*, §3.3. The two admissible indices $i\le j$
share their lifts of places. Their fields, sets of places and exponents may
all change. The map on the finite rigid classes is `LevelH2.down`.

Write the given distinguished class as the finite class of a fundamental
Tate cocycle $d$ at $j$. At $i$, `distinguishedClass_spec` supplies a
fundamental cocycle $c$ using `infiniteCompatibility_of_real` and the real
fundamental class theorem. The field inclusion `field_le` equips the two
level fields with the tower structures compatible with their embeddings
in the fixed algebraic closure.

The comparison of the arithmetic cocycles uses both components of Tate's
diagram from §3.1.

1. At each finite place, `finite_comparison` combines `tateFiniteInflation`
   with the product of translates of a single idèle coordinate. At each
   infinite place, `infinite_comparison` computes the sign and its power.
   These give `LocalComparison` at every place, in particular at all
   places of $i$.
2. `TateTower.entries` induces the comparisons to the global quotients.
   Up to a coboundary, the included idèle entries of $c$ are the weighted
   products of those of $d$. The weight is the order of the local kernel.
3. Admissibility supplies a reference place at each index.
   `TateTower.ratios_of_entries` combines the idèle calculation with the
   inflation relation on the common global idèle class. It produces a
   cochain relating the geometric ratio component of $c$ to the image of
   that of $d$ by `pushRatios`.

Finally `ratioTransition` applies this cochain equation to the finite cups,
including the change of exponent. It identifies the image of the finite
class of $d$ with the finite class of $c$. Thus $c$ itself witnesses that
the image is distinguished at $i$.
