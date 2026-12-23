# The neutral subgroup at a corrected twist

In §5.4 of Waldspurger's *À propos du lemme fondamental pondéré tordu*,
pp. 152–154, a twist representative $y$ is corrected by right
multiplication by $d$ in the geometric neutral centralizer $N$. The
embedding `DiagramIntegralTwist.corrected` starts in a chosen copy of
the neutral centralizer, maps to the original Levi, and applies the
rational automorphism inducing conjugation by $yd$.

`corrected_mono` uses the open immersion into the fixed group, the
monomorphism representing that group and the two isomorphisms in the
composite. `corrected_geometric` computes the image as $yNy^{-1}$.
Conjugation by $d$ fixes $N$ as a subgroup. The change of coordinates in
the source can be inverted before taking the image.

`corrected_range` identifies the image on rational points with the
pullback of $yNy^{-1}$ by `twistRationalMap`. Naturality gives one
inclusion. For the other, a geometric lift of a rational point is fixed
by every Galois automorphism by monicity. The extension lemmas in
`LeviCoverIndexProof` then give the rational lift and the required
equality of rational points. This argument concerns the full neutral
centralizer of the twist in the original Levi. A smaller Levi used for
orbit representatives may have a proper subgroup as its image.
