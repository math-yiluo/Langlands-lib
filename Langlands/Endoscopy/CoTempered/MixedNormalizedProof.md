# Normalized intertwining families for the mixed comparison

This is the normalized side of the argument on $\mathrm{GL}_N(E)$ in the
proof of Proposition 4.5.2 of Atobe, Gan, Ichino, Kaletha, Mínguez and Shin,
*Local intertwining relations and co-tempered A-packets of classical groups*
(arXiv 2410.13504v3, §4.5). The family has at least one block besides the
mixed block. The theorem `mixedNormalized` proves `MixedNormalizedStatement`
by combining the twisted character identity `mixedHatTrace` for the mixed
block alone with the normalized intertwining operators for two blocks.

Write $H$ for the representation of the complementary swapped family,
$I_0$ for the induction with exponents $-1/2,1/2$ attached to the mixed
block, and $j,q$ for the maps of the given extension with middle term
$H\times I_0$. By `mixedMiddleStructure`, the map $j_0$ in the
factorization of $j$ is the inclusion in a nonsplit extension
$0\to L\to I_0\to T_0\to 0$.

The identity gives a twisted endomorphism of $I_0$ whose twisted
distribution is the sum of those of the prescribed actions on $L$ and
$T_0$. The two irreducible constituents are inequivalent. As shown in
`mixedNormalizedSingleReduction`, Schur's lemma and the linear independence
of their twisted characters force the induced actions on both constituents
to equal the prescribed ones. Both single-block normalizers are empty
products, so constant families give `MixedNormalizedSingleStatement`.
The proof then applies `mixedNormalizedReduction`, in which
`MixedOperators.exists_middle_twist` recovers a twisted automorphism of
$I_0$ with those actions.

With this automorphism, `mixedMiddleHolomorphy` gives the twisted operator
$M$ on $H\times I_0$ at zero, normalized using the pair $(H,T_0)$.
`mixedPairArthur` identifies the actions for the two irreducible products
$H\times T_0$ and $H\times L$ in their respective normalizations. To use
naturality for both maps with the same normalization, `mixedPairRenormalization`
changes the normalization on $H\times L$ to the one for $(H,T_0)$. This
multiplies its operator by $c$, the nonzero value at zero of the holomorphic
extension of the ratio $b/a$ of the two normalizers in `MixedNormalizedStatement`.
Thus `mixedPairNaturality`, used inside the reduction, gives
$$
qM=Aq,\qquad Mj=c\,jS,
$$
where $A$ and $S$ are the prescribed quotient and submodule actions.

Finally `MixedOperators.Normalized.ofLift` takes the constant middle family
$M$ and the diagonal family $v(z)S$. Near zero, $v$ is $c$ divided by the
holomorphic extension of $b/a$, so $v(0)=1$. The identity
$a(z)Mj=b(z)j(v(z)S)$ holds on a punctured neighborhood of zero, as
required for `MixedOperators.Normalized`.
