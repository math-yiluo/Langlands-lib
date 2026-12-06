# Semisimple orbital integrability in split charts

`splitChartSemisimpleIntegrability` proves
`SplitChartSemisimpleIntegrabilityStatement`. At a split chart, take a
geometrically semisimple base point \(\gamma\). The theorem gives
integrability of the ordinary orbit function of \(f_j\) at any
stably conjugate base point and of the twisted orbit function of
\(\phi_j\) at any extension point whose ordered norm is associated to
\(\gamma\), for the compatible quotient measures in the statement.

Each complex Hecke function factors through the discrete coset space of
its open level, so it is continuous. Its finitely many nonzero cosets
give finitely many translates of the compact level that contain its
support. The two closed-range results of
`KottwitzSplitChartSemisimpleOrbits` apply respectively to the identity
twist on the base group and arithmetic Frobenius on the extension group.
Both point groups are Hausdorff, locally compact, and second countable.
`isClosedEmbedding_twistedOrbitFunction_id` turns each closed orbit
into a closed embedding of the quotient by its ordinary or twisted
centralizer. Pulling back a continuous compactly supported function along
this embedding preserves continuity and compact support. Compatibility
gives regularity of the quotient measure and hence finiteness on
compact sets, so
`integrable_twistedOrbitFunction_of_isClosedEmbedding` applies.

The use of properness of the semisimple twisted orbit map to control
compact support occurs in Arthur and Clozel, *Simple Algebras, Base
Change, and the Advanced Theory of the Trace Formula* (1989), Chapter 1,
proof of Lemma 3.2, printed p. 22 (`arthur-clozel-1989-base-change`).
Here the closed embeddings come from the separable polynomial and
cyclic norm arguments in the split coordinates.
