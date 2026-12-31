# Finite character expansions on double cosets

Arthur, *A stable trace formula III. Proof of the main theorems*, §5,
pp. 65–66, reorganizes character expansions at fixed height by orbits of
twists in (5.1). This module gives an algebraic test for the finite local
expansion used in `SourceTwistSamples`. It applies before projecting to
the prescribed central character.

For an open compact subgroup $K$, `sourceCoset` is the test attached to
a double coset by `HeckeAlgebra.Corner.doubleCoset`. Since those elements
span the corner, equality of two linear maps on these tests gives equality
throughout that corner (`sourceCoset_eq_on_corner`). Every Schwartz–Bruhat
test is bi-invariant under some compact open subgroup. Hence equality on
all the generators suffices for equality of the maps (`sourceCoset_ext`).

For a set $S$ of distributions, `SourceCosetExpansion` of $U$ asks for a
finite $T\subseteq S$ such that on the double cosets for each $K$, the
values of $U$ are a linear combination of those of $T$. The coefficients
can depend on $K$. The set $T$ must work for all $K$.

`sourceCosetExpansion_iff` identifies this property with membership in the
linear span of $S$. Given the corner expansions, take a test in the joint
kernel of $T$ and choose a subgroup under which it is bi-invariant. The
linear combination extends to the whole corner, so $U$ vanishes on that
test. The finite family lemma `mem_span_of_iInf_ker_le_ker` gives the
claim. Conversely, membership in the span gives a finite subfamily and a
single coefficient vector, which works on every corner.

`SourceFactor.CosetPacket` specializes $S$ to the union of the other
labels with the twists of a list of $n$ parameters in a selected label.
`cosetPacket_iff` uses the torus twist law to identify this criterion
with `SourceTwistExpansion`. It gives no bound on the number of orbits
needed for a given family of discrete characters.
