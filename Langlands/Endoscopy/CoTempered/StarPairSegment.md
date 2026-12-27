# Bounded comparison of two equal tempered blocks

`StarPairSegmentStatement` provides the `InitialBounded.Segment` used in the analysis of a repeated block in Atobe, Gan, Ichino, Kaletha, Mínguez and Shin, *Local intertwining relations and co-tempered A-packets of classical groups*, §7.5 and Appendix C, especially Remark C.1.2 and Theorem C.4.4(1). This is a sufficient criterion for the comparison, valid at each length $d\ge 2$ without a parity condition on the multiplicity.

Fix a packet table with injective occurrence code, labels, transfer operators, and actual Jacquet operators. The family of a base occurrence consists of the occurrences with its group family and degree parity. The derivative operators still act on all irreducible classes. Assume the segment attachment, positive rank, tower conditions, finite induction, and support geometry for the reflected action defined using a bicontinuous field automorphism, as in `StarSupportDerivativeStatement`.

For the full, left-deleted, right-deleted and doubly deleted induction operators assume the four identities `ECR.PairDerivative`. Require every column of the doubly deleted induction to be nonzero. An additive weight bounds the parameters in the family by a cap, and shortening the pair does not increase its weight. The packet hypotheses are as follows.

* `StarPairSegment.Sources` requires realized induction columns on the family whenever the enlarged parameter fits the cap. This applies both to insertion of two copies of the block and to insertion of the shortened pair, which is empty at length two.
* `StarPairSegment.Targets` requires a presentation with the given target occurrence whenever it contains at least two copies of the block.
* `TableJacquetData.EndpointMaps` requires, at multiplicity exactly two, a nonzero map of the model into normalized induction for a table Levi with prescribed linear factor `D.seg ρ d` and some smooth residual factor.

These hypotheses suffice for a bounded segment on `starFamilySpectrum`. In particular the first derivative at count two, multiplicity one on full columns, the character restriction laws, removal of a pair, and the cuspidal derivative laws follow together. The criterion assumes the derivative identities and the indicated maps into induction.
