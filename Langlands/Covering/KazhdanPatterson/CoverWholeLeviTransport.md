# Induction followed by Jacquet restriction, read in the whole cover

Let `σ` be a central two-cocycle on `GL_r(F)` with values in the `n`-th roots
of unity, over a nonarchimedean local field `F` with `n` invertible in `F`,
and let `D` be local splitting data giving the cover its topology. For a
subset `I` of the simple roots, the covered standard parabolic triple
`kpParabolicTriple σ D hn (kpRootShape r I)` lives in the literal cover. The
same parabolic, Levi and radical can also be read inside the full-root
covered Levi `kpStandardLevi σ Finset.univ`, which gives the functors
`kpLeviInduction` and `kpLeviJacquet` for the inclusion `I ⊆ Finset.univ`.

`kpWholeLeviInductionJacquetIso σ D hn I A` is an isomorphism, for every
smooth complex representation `A` of `kpStandardLevi σ I`, from the
normalized Jacquet module (with trivial radical character) of the
normalized induction of `A` in the literal cover to
`(kpLeviJacquet …).obj ((kpLeviInduction …).obj A)`. No genuineness is
assumed. The Library comparisons `kpNormalizedInductionWholeLeviIso` and
`kpNormalizedJacquetWholeLeviIso` treat the two functors separately for
genuine representations. This module gives the composite for an arbitrary
smooth `A`.

## Proof

The published equivalence `kpWholeLeviEquiv σ D` forgets the full-root Levi
subtype. Under it, the covered parabolic, Levi and radical correspond to the
subgroups obtained by reading them inside the full-root Levi; membership is
definitionally the same. The radical is a limit of compact subgroups, so its
modulus is unimodular, and the trivial-character normalized induction agrees
with the semidirect-decomposition normalized induction
(`normalizedInductionIso`). Group transport (`GroupTransport.inductionIsoApp`
and `GroupTransport.jacquetIsoApp`) then compares normalized induction and
normalized Jacquet restriction across the ambient equivalence. The pullbacks
along the induced Levi equivalence and its inverse cancel. The equivalence
of Levis given by transport agrees definitionally with
`subgroupOfContinuousEquiv`, which `kpLeviInduction` and `kpLeviJacquet`
use, so the composite has the stated target.
