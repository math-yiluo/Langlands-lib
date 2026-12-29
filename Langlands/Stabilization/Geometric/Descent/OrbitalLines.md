# Normalizing the orbital lines in an ordinary Jordan block

This is a criterion for the choice of basis in Arthur, *A stable trace
formula II. Global descent formulas*, §1, pp. 11–16. It uses the
invariant distribution basis and regular orbital normalizations of
*A stable trace formula I. General expansions*, §1, pp. 15–19,
(1.4) and (1.6). The criterion below is derived by linear algebra.

Fix the part \(p\), a semisimple class \(c\) represented by the slice,
and ordinary germ transport \(R\). Assume the descendant unipotent basis
is compatible with conjugation, including the required action on tests.
The local rational component group can be nontrivial.

`OrbitalLines` requires the span of the transported unipotent vectors
to equal the original block space. For each orbital class \(a\) of
that block it requires some nonzero complex multiple of its orbital
form to occur among the transported vectors. At an orbit belonging
to a regular stable class the multiple must be one. These conditions
are local hypotheses on the distributions.

`orbitalLines_iff` proves that they are equivalent to existence of a
unique rescaling of the ambient basis that fixes the regular forms,
is trivial away from the orbital labels of this block, and gives
`BlockInput` for the rescaled transport. The latter supplies the
ordinary basis via `BlockInput.installed`. It includes descent of
every vector of the original block into the full unipotent span.

The proof first passes to **distinct component orbits**. The vectors
indexed by these orbits are linearly independent, so two transported
vectors on the same orbital line must coincide with the same scale.
This gives uniqueness even when several unipotent labels produce that
vector. Choose the prescribed unit on each orbital line and one on the
remaining labels. Regular germ transport is unchanged. Induction on
the span of transported vectors then gives descent to a unipotent
linear combination. Conversely, the installed basis has the transported
range, so its span and normalized orbital vectors give the two required
conditions. The uniqueness assertion concerns only the change of scale.
