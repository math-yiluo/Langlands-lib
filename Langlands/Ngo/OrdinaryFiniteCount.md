# The ordinary comparison as one identity between finite counts

`OrdinaryFiniteCountStatement` is an internal criterion for the comparison in Ngô, *Le lemme fondamental pour les algèbres de Lie*, §1.11, using the local count of Proposition 8.2.5. In the notation of `OrdinarySingleCountStatement`, choose the unique completed parameter $\xi$, matching torus isomorphism and a lift of geometric Frobenius. For every pair of smooth stabilizer models with connected special fibres satisfying `IntegralConjugation` over the completed unramified extension, both coset groupoids can be formed and are finite. Their stable masses have positive real parts.

Let $U$ be the integral points of the ambient stabilizer model $M$, and let $V$ be the pullback of the integral points of the endoscopic model $N$ under the matching torus isomorphism. With $C=U\cap V$, both relative indices are positive. The ordinary comparison is equivalent to

$$[V:C]\,\#_\xi A = |k|^{r}\,[U:C]\,\# B.$$

Here $r$ is the intrinsic resultant exponent, $\#_\xi$ uses `CosetFibre.weighted` with its inverse character convention, and $\#$ denotes stable groupoid cardinality. Finiteness of the two skeletons is a consequence. Existence of stabilizer models satisfying integral conjugation and the equality of the counts are separate questions.
