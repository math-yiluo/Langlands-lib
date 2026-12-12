# Reduction of the split Hecke integral identity to constant terms

The split regular centralizer is the diagonal Levi. Its normalized quotient
measure is the pushforward of the product of radical and compact Haar
measures along \((u,k)\mapsto H u k\). The compact Haar factor has mass one,
and invariance of the functions under compact conjugation removes the
compact coordinate. On the cover, the normalized splitting transports this
compact Haar measure to the compact subgroup used to parametrize conjugation.

The change of variables on the radical sends \(u\) to \(d^{-1}u^{-1}du\),
where \(d\) is the corresponding diagonal element. Its Haar scaling is the
ratio of the half modulus to the Weyl factor. On the cover the canonical
radical lifting intertwines this change of variables with conjugation by the
diagonal lift. Consequently the Weyl-normalized orbital integrals are the
radical integrals multiplied by the half modulus.

`kpHeckeIntegralIdentity_diagonal_iff_constantTerms` makes this reduction
for the split regular locus of Kazhdan–Patterson (1986), Proposition 5.1.
The lift must project to the diagonal power and commute with the lifts of
the base centralizer. The functions must be continuous and invariant under
the respective compact conjugations. The normalized quotient measure gives
one implication. Every regular right-invariant quotient measure is a finite
nonnegative multiple of it, which gives the other implication.
