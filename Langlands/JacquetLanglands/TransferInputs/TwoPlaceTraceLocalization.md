# Two-place character identities from matching tests

The two-place identity follows from a finite identity of products of traces on matching
regular tests. The split terms are assumed generic with unitary central characters. The
division terms are finite-dimensional, irreducible and have positive natural
multiplicities. One term has the prescribed division representation at the first
place and the trivial division representation at the second.

At each corresponding pair the ordinary regular character theorem provides the
split value, and finite-dimensionality identifies every division value with the
trace of the group element. The matching-test localization evaluates those values
simultaneously at the first place and again at the second place, with the Haar
measures of the trace identity. Regular transfer supplies the tests and the matching
Haar integral identity normalizes them. Substituting the evaluations gives the product
character formula at the prescribed elements. The square-integrability and
grouping lemma supplies the two-place identity from this formula.

This is the local passage from tests to characters: from the matching-test trace
identity at the end of Deligne–Kazhdan–Vignéras, §B.1.b (printed p. 79), to the
pointwise product character equation at the opening of §B.1.f (printed p. 81). The
evaluation by small matching tests near corresponding regular elements follows
Badulescu, §5, proof of Proposition 5.8, printed p. 734; the common coefficient cutoff
of `DivisionCoefficientCutoff` implements it. The square integrability of the split
factors uses the criterion of DKV, §B.1.c (printed p. 79): a generic representation
whose character does not vanish on the elliptic set is square integrable. The trace
comparison after global spectral extraction is the hypothesis of the theorem.
