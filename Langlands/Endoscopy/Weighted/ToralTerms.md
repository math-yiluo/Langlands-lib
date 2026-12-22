# The weighted integral of a matched rational class

For the local constancy argument, `LocalLieFamily.IntegralMatch` strengthens
`ClassMatch` by comparing the two tests on the model Lie lattice. For the
chosen vector of the first class it provides a simultaneously diagonalized
partner $z$ in the second class. Every rational translate of the first
vector lies in the ambient lattice exactly when the same translate of $z$
does. The chosen vector of the second class may be $n\cdot z$ for any
rational Levi element $n$.

`IntegralMatch.unitTerm_eq` proves equality of the two weighted unit
integrals with standard measures if the two toral points represent the
given parameters and the valuations of corresponding roots agree.
`IntegralMatch.discriminant` applies the discriminant formula of
`OrdinaryChart` at each parameter. Additivity on the product of root values
gives equality of valuations, hence equality of the residue-normalized
discriminant factors.

The remaining comparison adapts the representative change in
`LocalOrbitIndependenceProof`. Simultaneous diagonalization identifies the
ambient stabilizer of the original vector with that of $z$. Conjugation by
the image $r$ of $n$ now carries this subgroup to the second stabilizer,
preserving the Haar measures normalized on their largest compact subgroups.
`weightedLieIntegral_eq_of_same_locus` uses compatibility with the common
ambient Haar measure to transport the quotient integral by
$[g]\mapsto[rg]$. The orbit function on the right evaluates the test on
$g^{-1}\cdot z$, giving the original value by the lattice condition. For
the Arthur weight, left multiplication by $r$ translates all projected
vertices by the same vector. Translation invariance of the hull volume
therefore gives equality of the weights as well.
