# Recovering the model lattice and its inverse image

`hyperspecialTest` proves [HyperspecialTestStatement](HyperspecialTest.md).
The first step uses `Lie.kernelFunctional_naturality` for the map from
the integral ring $R$ to $F$. Every functional coming from an integral
point has values in $R$. Conversely, if all values of the functional are
integral, lift each value to $R$. Injectivity of $R\to F$ shows that the
lift is $R$-linear. Apply the inverse of `Lie.kernelFunctional` over $R$
and naturality to recover an integral point with the required image.

The set of forms on which the extended functional is integral contains
zero and is closed under sums and multiplication by elements of $S$.
Use tensor induction to pass from integrality on $W_G$ to integrality on
$S\otimes_R W_G$. Use span induction to pass from integrality on the
specified generators to integrality on $1\otimes W_G$. This proves the
coordinate criterion in both directions.

The root coordinates agree under the cover. For the toral coordinates,
integrality passes to the ambient group by restriction of characters. To
reflect it, take a character $\psi$ of the covering torus. By
[isogenyDenominator](IsogenyDenominatorProof.md), some ambient character
restricts to $(0,n\psi)$ with $n$ the Weyl group order prime to $p$.
By [toralValuation](ToralValuationProof.md), $v(n)=1$. Thus the ambient
bound on this character gives the same bound on $\psi$. Extensionality
now gives the inverse image equality for the two lattices.

Finally, strict positivity bounds the toral coordinates of the central
vector and its root coordinates vanish. It belongs to the ambient lattice,
so adding it preserves membership in that additive subgroup. Combine this
with the inverse image equality.
