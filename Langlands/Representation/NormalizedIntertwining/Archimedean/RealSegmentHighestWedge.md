# Highest vectors in exterior tensor products

`HighestStep.realSegmentHighestWedge` gives an algebraic occurrence criterion for translation by an exterior power. Let $E_{ab}$ on a complex vector space $W$ obey the matrix unit bracket relations. Let $x\ne0$ be a highest vector of weight $\mu$ for the upper triangular Borel. Let $S$ be the image of a strictly decreasing map $f$ from `Fin r` to `Fin n`. Suppose that for each $k\in S$ and $i<k$ the number

$$
 d_{ki}=\mu_i-\mu_k+k-i-1+\mathbf{1}_S(i)
$$

is different from $0$ and $-1$. Then $W\otimes\bigwedge^r\mathbb C^n$ contains a nonzero highest vector of weight $\mu+\mathbf{1}_S$. The criterion includes $r=0$. It uses only the stated Lie algebra action on $W$ and does not require finite dimension or irreducibility.

This is a derived application of `realSegmentHighestCoefficient` to exterior multiplication, motivated by the change of infinitesimal character in Mœglin–Waldspurger, §I.7. The criterion itself concerns Lie algebra weights. Its use for a particular representation requires a starting highest vector and the numerical exclusions above.

The action on the exterior power is `exteriorPowerDerivation` applied to the defining matrix units. Its bracket relation follows from `exteriorPowerDerivation_commutator`. Left currying of the universal alternating map gives insertion of $e_i$. Splitting off the first term of the derivation sum gives the insertion identity. On a basis monomial either $i$ occurs, so inserting it gives zero, or it is absent, so every $E_{li}$ acts by zero. The monomial is nonzero for injective indices by linear independence of exterior products of a linearly independent family.

The proof fixes a subspace and a functional on the first factor using `exists_leading`. Induction on $r$ starts with $x$ tensored with the empty monomial. Removing the largest selected index $k$ leaves all exclusions for the remaining indices unchanged. For the lift at $k$, the weight already includes the increments at the smaller selected indices. Hence the two quantities required to be nonzero by `realSegmentHighestCoefficient` are exactly $d_{ki}$ and $d_{ki}+1$. At each stage the projection to the exterior factor stays a nonzero scalar multiple of the monomial with indices in decreasing order. This proves nonvanishing of the resulting highest vector.
