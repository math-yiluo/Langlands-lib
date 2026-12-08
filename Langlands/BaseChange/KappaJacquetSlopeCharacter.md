# The determinant-twisted Jacquet character on a contracting chamber

Let \(P^{-1}gP\) be the block diagonal embedding of an element \(m\) of the
product Levi. Assume \(m\) diagonalizes within the Levi over a local field
extension along a closed embedding, with constant eigenvalue valuations
within blocks and strictly increasing valuations across blocks.
`kappaJacquetSlopeCharacter` compares a given twisted local value \(c\)
at \(g\) with a given twisted local value \(d\) at \(m\) for the admissible
normalized Jacquet module. The operator on the quotient is induced by
the ambient determinant-twist intertwiner. With \(\chi=\kappa\circ\det\)
and \(\delta_B\) the positive block modulus, the equality is
\[
c=\chi(P)^{-1}\delta_B(m)^{1/2}d .
\]

Conjugating by \(P^{-1}\) gives the ambient value \(\chi(P)c\) at the
embedded \(m\). The split diagonalization gives a cofinal family of
compact open Iwahori contractions by
`exists_iwahoriContraction_of_conj_diagonal`. At a point in the determinant
character kernel, `kappaNormalizedJacquetLocalCharacter` compares this
ambient value with the normalized Jacquet value times the positive half
modulus. At a point outside the kernel, both given values vanish by
`HasTwistedCharacterValue.eq_zero_of_not_mem_ker`, using the pulled back
determinant character for the action on the Levi. Cancelling \(\chi(P)\)
gives the equality.

The comparison uses the Casselman identity on the contracting chamber
in Clozel, *The fundamental lemma for stable base change*, §2.1, proof
of Proposition 2.1, pp. 261–262, together with the determinant-twisted
covariance of Henniart and Herb, *Automorphic induction for GL(n)
(over local non-Archimedean fields)*, §3.9, p. 143.
