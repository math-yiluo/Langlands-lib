# Geometric twisted traces for relative induction and Jacquet restriction

`exists_relativeGeometricTwistedTrace` gives the fixed Weyl representative
expansion of the twisted trace of the relative Jacquet module of a relative
induction in positive rank. Both relative functors on the left are unnormalized.
The normalized geometric terms on the right take the inverse half-modulus
twist of the inducing representation as input. Each term's distribution is
then twisted by the half modulus of the output refinement.

The proof applies `exists_productLeviGeometricTwistedTrace` to the normalized
input. The normalization equivalence preserves the values of induced functions,
so its transported σ-intertwiner satisfies the required evaluation law.
The relative Jacquet comparison identifies the inverse half-modulus twist of
the relative quotient with the normalized quotient and intertwines the
operators on their coinvariant classes. This transports admissibility and the
twisted distribution. Multiplying tests by the output half modulus cancels
its inverse on the relative trace and gives the claimed sum. The evaluation
law on each normalized piece is the one from the geometric filtration.

Rogawski's Lemma 8.1 in *Trace Paley–Wiener theorem in the twisted case*
(1988, printed p. 222) uses the fixed Weyl pieces of the Jacquet filtration.
The half-modulus twists here implement the change of conventions for the
relative and normalized functors in that expansion.
