# Transport of stable distributions under auxiliary identifications

Consider the change of auxiliary data of Mœglin–Waldspurger, vol. 1,
I.2.5, pp. 38–39. Assume the hypotheses `Glue.Covers` for the
[comparison of stable orbital integrals](ArchAuxiliaryQuotient.md) and
`Glue.Equivariant` for [continuity on tests](ArchAuxiliaryFamily.md).
The stable quotient identification `Glue.stableEquiv` is a continuous
linear equivalence. Indeed, after composition with the projection on
tests it is the continuous gluing map followed by the second projection.
The same argument applies to the inverse, by the inverse formula on
representatives.

Write $b$ for the downstairs homeomorphism and $\pi_1,\pi_2$ for the
two auxiliary projections. For any set $Z$ downstairs on the second
side, pullback along this equivalence takes continuous forms supported
on $\pi_2^{-1} Z$ to forms supported on $\pi_1^{-1}(b^{-1} Z)$ and
reflects this condition. The proof uses the equality of projected
topological supports of corresponding tests under $b$, then the
surjectivity of gluing on tests.

Suppose $O=b^{-1}N$, both $O,N$ consist of semisimple points, and $b$
is induced by a twisted chart isomorphism (`Glue.Supports`).
`Supports.over` identifies the preimage of the whole locus over $N$
with the locus over $O$ in the sense of
[semisimple support](SemisimpleSupport.md). The underlying group
isomorphism identifies the centralizers by compatibility with twisted
conjugation. It preserves unipotence in both directions by restriction
of representations. Equivariance for left translation therefore
transports the commuting decompositions defining these loci.

Applying the support comparison to the locus over $N$ gives `Glue.dual`,
a complex linear equivalence of the two spaces of supported stable
distributions in the direction opposite to the test map.
