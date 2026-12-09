# Lang maps for exchange and product automorphisms

`langSurjective_exchange` computes the square coordinate by coordinate, using
commutation for the second coordinate. For a prescribed Lang value \((a,b)\) it
chooses \(x\) with \(x^{-1}\phi(x)=a\iota(b)\) and sets
\(y=\iota^{-1}(xa)\). Substitution gives the two coordinates of the desired
value. Separate choices of witnesses in the two factors solve the Lang equation
for the square. `langSurjective_pi` chooses a witness at each index and combines
the component equations by function extensionality. `langProduct` packages the
two proofs.

For an exchanged pair of integral general linear groups in U4, the exchange
equivalence gives condition (a) and the two surjectivity statements give
conditions (b) and (c) with \(l=2\). The conditions are those of R. E. Kottwitz,
*Base change for unit elements of Hecke algebras*, Compositio Math. 60 (1986),
§1, printed p. 240 (`kottwitz-1986-base-change-unit-elements`, SHA-256
`c1fbf6cf746b2d12fd1a0c3e6798f5346faa7d3efbb5dc5e6a8f18fb2376d670`).
