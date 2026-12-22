# Hecke equivalence on an actual discrete fibre

`HeckeEquivalenceStatement` is an internal step toward the decompositions in
Arthur, *The Endoscopic Classification of Representations*, §1.5, pp. 45–46,
Theorem 1.5.2 and (1.5.3)–(1.5.5), and Mok, *Endoscopic Classification of
Representations of Quasi-Split Unitary Groups*, arXiv:1206.0882v5, pp. 34–35,
Theorem 2.5.2 and (2.5.1)–(2.5.8).

Take the ordinary `HeckeDiscrete` data at a radius `t` and an image class `c`
under `q`. The source space is the closed span of the isotypic parts selected
at some admissible level in this fibre. Its operators are the compressions of
the integrated right action on the canonical automorphic quotient. On the other
side take indexed `TestAction` realizations with isometric group actions for
the same Haar measure and symmetric tests. The index can include repetitions.

Assume `TraceMatchStatement`, `TraceEquivalenceStatement` and
`SumEquivalenceStatement`. Require a family of symmetric tests approximating
local probability kernels in the sense of `ApproximatesLocalKernels`. The
finite sets in this hypothesis index cofinal approximation. There is no
requirement here that a test belong to its indicated level. Products and
adjoints of represented tests must again be represented by common symmetric
tests on both sides. For each symmetric test the actual compression must be
trace class and the individual occurrence traces must sum to its trace.
Individual trace class on the occurrence side is part of `TestAction`.

The conclusion is a surjective complex linear isometry onto the external
Hilbert sum, intertwining the symmetric tests coordinate by coordinate. The
statement leaves the determination of the family, multiplicities, character
comparison and coverage of the spectrum by the fibres to separate arguments.
It claims neither uniqueness of this isometry nor equivalence on unsymmetrized
tests when local symmetries are imposed.
