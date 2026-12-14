# Satake parameters of a discrete term in scalar packet moments

For a multiset $s$ of nonzero complex numbers, `eulerCoefficientBound s` is
$$B(s)=\prod_{z\in s}(1+|z|).$$
Multiplying a polynomial by $1-zX$ replaces a coefficient by its difference with $z$ times the preceding coefficient, taking the latter as zero in degree zero. Induction on the multiset and the triangle inequality bound every coefficient of the Euler polynomial by $B(s)$. Taking the signed coefficient gives `norm_elementaryCoefficient_le`.

For a fixed $p$-adic field $K$ and rank, the normalizing factors in the standard spherical Hecke scalars are fixed. `exists_standardHeckeScalar_sq_bound` multiplies the coefficient bound by their absolute values and applies the triangle inequality against the prescribed scalars at $A$. Squaring and summing gives a uniform bound when $B(s)$ has a uniform bound.

## Detection

`satake_eq_of_packet_moments` takes the diagonal packet formula of `Langlands.Analysis.PacketEigenvalues` with tuples of standard Hecke scalars for a varying parameter $b(z)$ and one separate parameter $D$. It requires the identities for all words in operator differences, the adjoint and commutation hypotheses, an essential bound on $B(b(z))$, and $b(z)\ne A$ almost everywhere. Given a joint eigenvector with the scalars of $A$ pairing nontrivially with the initial packet, it concludes that the separate coefficient is nonzero and $D=A$.

The proof uses `eq_of_standardHeckeScalar_eq` from `TwistedHeckeScalars` twice. First it excludes equality of the varying scalar tuple with the prescribed one almost everywhere. Then it recovers the multiset from the equality of the separate tuple with the prescribed one furnished by `HasScalarPacketMoments.atom_of_eigenvector`. The argument is local to one place and assumes the packet formula for the given operators.
