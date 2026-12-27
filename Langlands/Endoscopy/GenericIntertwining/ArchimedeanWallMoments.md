# Compact averages for a pair of inducing maps

The comparison of unnormalized integrals in the setting of AGIKMS, Appendix A.6, p. 151, involves an evaluation functional on smooth vectors. Continuity of this functional in the smooth topology alone does not justify passing it under a Hilbert-space integral. This module combines [compact tests for Weyl integrals](ArchimedeanCompactTest.md) and [detection by compact moments](ArchimedeanDetection.md) to work with continuous functionals on the Hilbert space.

## Transferring one integral

`WeylLift.Projection.transfer` compares operators $J,U$ realizing the original and refined integrals. It assumes a projection of the integration quotients preserving the measures, the original measure law, a unitary refined inducing representation and integrability of the refined scalar weight. Let $F,H$ be the original and refined inputs and $Y$ a proposed continuous refined output. Choose a continuous family $m(k)$ in the compact part of the target zero Levi indexed by a compact group with normalized Haar measure, with $m(1)=1$.

For every continuous coefficient form $d$ and left-finite weight $t$, suppose a single continuous Hilbert functional $L$ gives the two identities
\[
 \int t(k)d(H(g\,w_{M}(m(k))))\,dk=L(F(g)),\qquad
 \int t(k)d(Y(g\,m(k)))\,dk=L((JF)(g)).
\]
Here $w_M$ pulls the target zero Levi back to the source. `Projection.test` gives the second identity with $UH$ in place of $Y$ from the first. Density of the left-finite weights gives equality of the continuous scalar integrands without the weights. Evaluating at the identity and separating vectors gives $UH=Y$.

## Producing the functionals

`RefinementComparison` specifies two injective inducing maps, with continuous evaluations on smooth vectors, compatible refined coefficient actions and parameters, and an identification of evaluations at the identity on corresponding smooth vectors. It gives [picture embeddings](ArchimedeanWallEmbedding.md) `source` and `target` commuting with flat transport.

`averages` uses the maximal compact group of the target zero Levi with $m(k)=k^{-1}$. Under admissibility of the original target coefficient, the compact moment of the target evaluation extends to a continuous Hilbert functional. Equivariance propagates compatibility at the identity to all Levi elements. It follows that this same functional calculates the compact averages of both lifted sections. The sections may be chosen independently, which also allows the use of these averages in the reverse direction.
