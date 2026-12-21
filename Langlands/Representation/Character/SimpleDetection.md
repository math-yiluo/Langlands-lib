# Detecting a simple representation from its distribution character

`CharacterSeparation.nonempty_equiv_of_distribution_eq_simple` compares
two admissible complex representations of a Hausdorff, locally compact,
totally disconnected topological group with Borel measurable structure and
a Haar measure. If their distribution characters agree and the second
representation is irreducible, the two are equivalent. There is no
finite-length assumption on the first representation.

This is an internal strengthening of the character separation argument
in `SeparationProof`. It allows identification of a terminal
representation by its character when only the assigned model is known to
be irreducible.

## Transferring the full matrix action

Let \(f,g\) be actions of a complex algebra on finite-dimensional spaces
\(M,N\), respectively. Suppose their traces agree at every element and
\(g\) is onto \(\operatorname{End}(N)\). Evaluating at the unit gives
\(\dim M=\dim N\). If \(f(x)=f(y)\), then
\[
 \operatorname{tr}(g(x)g(z))=\operatorname{tr}(g(y)g(z))
\]
for every \(z\). In a basis, `Matrix.ext_iff_trace_mul_right` and
surjectivity give \(g(x)=g(y)\). Composing a linear section of \(g\)
with \(f\) thus gives an injection from \(\operatorname{End}(N)\) to
\(\operatorname{End}(M)\). These spaces have the same dimension, so the
composition is surjective. This proves `surjective_of_matching_traces`.

## Passing through compact open subgroups

`MatchesCorners` compares the traces of the Hecke corner actions on fixed
vectors at every compact open subgroup. Distribution equality implies it
by `distribution_corner`. In particular both fixed spaces have the same
dimension. When they are nonzero, the second space is simple as a corner
module. Burnside surjectivity (`SandwichDimensionBound.action_surjective`)
and the preceding argument then give the full endomorphism algebra on the
first fixed space.

`MatchesCorners.irreducible` first detects a nonzero vector in the first
representation using a compact open stabilizer of a nonzero vector in the
second. Given a nonzero vector in a subrepresentation of the first and
any other vector of the first, take a compact open subgroup fixing both.
A rank-one map takes the first vector to the other. The corner realizes
this map and respects the subrepresentation by functoriality of the
corner action. Thus any nonzero subrepresentation is the whole space.
Character separation for two irreducibles now gives the claimed equivalence.
