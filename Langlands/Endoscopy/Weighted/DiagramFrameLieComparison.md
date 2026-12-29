# Comparing representatives inside the integral centralizers

The comparison preceding (3) in Waldspurger, *À propos du lemme fondamental pondéré tordu*, §5.4, p. 153, changes the transporter by a neutral element. This module identifies the action on Lie vectors of the resulting isomorphism of the two connected centralizers. It concerns the large neutral groups before passage to the smaller Levi.

`DiagramIntegralTwist.inner_over` identifies the automorphism over the separable closure by checking it on points. Density applies because the ambient group is smooth over a separably closed field. `compare_lie` then differentiates the square with the two centralizer embeddings. The differential of the isomorphism of the intersected models on the generic fibre acts, after embedding and scalar extension, by the corrected transporter $y d$.

Take `S` from `Family.Common`, with source twist $i$. For each survivor $k$, `targetOrbit` and `targetRep` are the images of the source orbit and representatives under the differential of the isomorphism `S.model k` from that comparison.

* `targetRep_image` identifies the embedded representative with `S.vector k`, the vector used in the integral Jordan family and the common average.
* `targetOrbit_iff` characterizes membership by the transported Lie class at $k$. It uses the conjugation test `DiagramClassTransport.class_iff` and the source orbit bijection. In the reverse direction the inverse differential recovers a source vector and injectivity of the source embedding identifies it with the preimage given by that bijection.
* `target_representatives` transports coverage and separation under the rational group isomorphism. It holds even when the orbit has no rational points.
