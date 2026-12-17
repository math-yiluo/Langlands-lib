# The fixed group over a twisted quotient

`CameralTwistedFixedStatement` formulates the smooth commutative group of
Ngô, *Le lemme fondamental pour les algèbres de Lie*, Lemmas 2.4.1 and
2.4.4 (pp. 33 and 35), by its functor of points. This module states its
existence. It proves the construction of the group homomorphisms from a
given evaluation.

Let the reduced root datum have finite root set and finite free character
and cocharacter lattices. Assume the good characteristic bound for a
base of this datum. Over any scheme over the field, fix an étale right
torsor, an action of its discrete group on the root datum, and a twist of
the toral quotient diagram. The statement asks for a smooth affine
commutative group scheme over the twisted quotient and one evaluation
that represents the fixed functor for every auxiliary change of torsor.
Affineness here is relative to the quotient.

For a section over a parameter $c$ and a pair consisting of an outer frame
and a split lift, `Evaluation.eval` gives a torus value. Its two laws are
naturality in the test scheme and equivariance for simultaneous changes of
frame and lift. `Evaluation.family` restricts the section along all maps of
tests and evaluates there. The two laws give membership in `families`.
Precomposition preserves the group law on sections, so this is a group
homomorphism. Composing with `reframe` gives `inFrames`.
`IsFixed` requires bijectivity on every test, including for the identity
change of torsor. `IsRoot` is the corresponding condition with image the
root subgroup. Only `IsFixed` is required in the existence statement.

The formulation extends the finite Galois description to étale torsors
for discrete groups. The reason for this generality is local triviality.
After choosing a frame, the fixed functor is the split one, and changes
of frame act by root datum automorphisms. Transitions that are locally
constant can be checked on the open subsets where they are constant.
Only the Weyl group acts in taking fixed points on each split chart.
