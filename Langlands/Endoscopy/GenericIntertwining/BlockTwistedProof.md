# The twisted Whittaker equation on block models

`BlockModels.twistedWhittaker` proves the block form of AGIKMS,
*Local intertwining relations and co-tempered A-packets of classical groups*,
arXiv:2410.13504v3, Theorem 1.8.1(2), stated in `BlockTwistedStatement`.
For a normalized value \(R\) at zero and every source vector \(f\), it gives
\[
  \Omega'_0(\operatorname{source}_{w\pi,0}(Rf))
    = \Omega_0(\operatorname{source}_{\pi,0}(f)).
\]
Both Jacquet families use the specified self-dual measure. The inducing
functional for the permuted family is the original functional composed
with the inverse tensor reindexing.

The proof applies `ChamberCoefficient.twisted` from `BlockTwistedReduction`
to `chamberCoefficient` from `BlockCoefficientProof`. The latter supplies
the chamber identity. The reduction uses the matching of each block with
the pinned twist of the block at its reversed image to obtain the comparison
with scalar one. It then transports this comparison from a presentation
of the normalized value to \(R\) itself.
