# Ordinary conjugation of tangent vectors and Cayley boxes

`ordinaryTangentConj` conjugates the infinitesimal unit and fixes
the infinitesimal multiplier. This linear equivalence preserves the
involution equation and carries the tangent commutation equation at
\(x\) to the equation at \(g x g^{-1}\). Its inverse is conjugation by
\(g^{-1}\), which gives the basis transport in
`isCentralizerTangentBasis_ordinaryTangentConj`.

The Cayley relation in `KottwitzCayleyChart` is equivariant under
this conjugation. Applying equivariance in both directions gives
`preimage_cayleyBox_ordinaryCentralizerConj` at every level, with the
transported basis on the target. For the geometric tangent comparison,
`transportTangent_ordinaryTangentConj` uses multiplicativity of
coefficient extension to move the conjugator into the geometric
points. The inverse geometric conjugation then recovers the original
vector after coefficient extension.
