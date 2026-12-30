# The mixed connected source in matrix coordinates

`MixedChartTraceStatement` combines the [GL block chart](MixedBlockChartStatement.md) with the [induced trace calculation](MixedInducedTraceStatement.md). This is a derived application of the ordinary identity of Theorem 1.8.1(1), the paired extension convention in §1.10 and the transfer calculation of Lemma 6.3.1 to Appendix D.2 of AGIKMS, [arXiv:2410.13504v3](https://arxiv.org/abs/2410.13504v3), pp. 27, 29–30, 106–107 and 181–182.

## Input and normalization

Start with the proper tempered induction, presented residual key, smaller residual packet and ECR2 assumptions, ordered image and lifting hypotheses, reflection and component data, residual selection or endpoint conditions, and multiplicity hypotheses of `MixedInducedTraceStatement`. Use ECR1 on strictly smaller tempered parameters. The residual dimensions sum to the residual component index and the number of induction pieces times this index equals the ambient index.

Use a common parabolic lift with separate GL and residual actions. In a measured chart $\alpha$ the GL action is a signed permutation of blocks of equal widths along each cycle. Use the pinned twist associated to a continuous field involution, with invariant block Whittaker data. Take a representation equivalence to the external product of admissible irreducible blocks with one-dimensional Whittaker spaces and specified nonzero forms. The GL subgroup in the original coordinates projects into each of the block subgroups and contains every coordinate axis of these subgroups, with the indicated character on it.

The GL product Whittaker space then has rank one. The GL automorphism has a positive period, and the nonzero product functional transported by the representation equivalence determines a unique extension fixing that functional. The extension fixes all the GL Whittaker forms under consideration.

## Cycles and the paired action

The coordinates include the rotation of each cycle, redistribution of signs, the sum of the signs weighted by widths, the terminal twist and the transported product measure. Each cycle has width strictly below the ambient degree. Its initial representation, in the coordinates of this width, is admissible, irreducible and fixed up to equivalence by the terminal twist. A cycle with trivial twist can involve a pair of non-selfdual blocks.

Use `IsBlockCharacterSource` at each initial representation. The trivial twist uses the ordinary character. The other case has a Whittaker-normalized presentation and either a principal matching chart or a composite chart with its own identity. Require `OrderedResidual.Geometry` and `CycleTarget`, including single transfers, the target tensor formula and the point-normalized defining identity. Then `MixedLevi.InducedSource` holds for the same extension. This includes its paired tensor formula at every residual occurrence and invariance on the inducing space. Under the stated ordinary cell comparisons, smoothness, admissibility and splitting hypotheses it yields the induced ranks and invariance, `FixesGeneric` and the connected trace at the exact component index.

The calculation is conditional on the indicated charts and identities. It neither constructs all the geometric data of a classical group nor proves an exceptional Whittaker equation or the ambient endoscopic identity.
