# Frobenius reciprocity for normalized parabolic induction

Let \(G\) be a locally compact nonarchimedean group and let \(P=M\ltimes U\) be a semidirect
decomposition of subgroups of \(G\), with \(U\) closed and unimodular. For complex smooth
representations \(\pi\) of \(G\) and \(\tau\) of \(M\), `normalizedFrobeniusEquiv` gives a
complex-linear equivalence
\[
\operatorname{Hom}_G(\pi,i_P^G\tau)
\;\simeq\;
\operatorname{Hom}_M(r_P^G\pi,\tau).
\]
Here \(i_P^G\) is smooth induction with the positive half modulus and \(r_P^G\) is
\(U\)-coinvariants with the inverse half modulus. `rank_hom_normalizedInduction` records the
equality of cardinal ranks.

The proof uses `Induction.smoothFrobeniusEquiv` to evaluate an induced function at \(1\).
The resulting \(P\)-intertwiner kills the \(U\)-relations because both the Levi projection
and the half modulus are trivial on \(U\). `frobeniusDescend` factors the map through the
coinvariants and cancels the two half-modulus characters on \(M\).
`jacquetMk_parabolic` expresses the image of \(\pi(p)v\) in the coinvariants in terms of
the normalized action of the Levi part of \(p\). This verifies equivariance for
`frobeniusAscend`, which composes an \(M\)-intertwiner with the quotient map.
The quotient universal property makes these maps inverse. `homIntertwiningEquiv`
identifies categorical morphisms of smooth representations with the corresponding
equivariant linear maps.

This is the trivial-radical-character case of Bernstein and Zelevinsky,
*Induced representations of reductive p-adic groups I* (1977), §1.9(b), printed p. 445,
expressed using actual subgroups and their Haar modulus.
