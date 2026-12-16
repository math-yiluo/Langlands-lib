# Split transfer and the resultant on the toral quotient

`Langlands.Ngo.ToralTransferStatement` is the invariant-ring calculation for Ngô, *Le lemme fondamental pour les algèbres de Lie*, Publ. Math. IHÉS **111** (2010), §§1.9, 1.10.2–3 and 1.11.2, pp. 18–22. This module defines the split morphism and the product giving a resultant, and states their properties.

Let $R$ be a Noetherian commutative ring, $X$ a finite free abelian group and $Y$ the other lattice. Consider two root data $G,H$ on these groups with finite root sets, the same pairing and every root and coroot pair of $H$ also a pair of $G$. Assume $G$ is reduced and its Weyl group is finite. Put $A=\mathrm{Sym}_R(R\otimes_{\mathbb Z}X)$ and $B_P=A^{W_P}$ for either root datum $P$. These are `toralAlgebra` and `toralInvariants` in `Langlands.Ngo.ToralQuotient`.

The statement gives an inclusion $B_G\subseteq B_H$ which is finite as a ring map. Its relative spectrum `toralTransfer` is finite and the covering map $\mathrm{Spec}(A)\to\mathrm{Spec}(B_G)$ factors through the corresponding covering for $H$ followed by this morphism over $\mathrm{Spec}(R)$. The Weyl action inclusion gives the ring inclusion. Finiteness is motivated by the finite toral cover and the fact that $B_H$ is a submodule of $A$ over the Noetherian ring $B_G$.

For a set $S$ containing exactly one representative from each opposite pair of complementary roots and no other elements, `toralResultantProduct` is the product of their linear forms in $A$. The statement gives an element $r$ of $B_H$ with this underlying product, and in $B_H$ it gives

$$\nu^*D_G = D_H\,(-1)^{|S|}r^2.$$

Here $D_P$ denotes the `rootDiscriminant` function, the product over **all** roots. Each complementary pair contributes $d\alpha\,d(-\alpha)=-(d\alpha)^2$, explaining the sign. This is the identity of functions behind the equality of divisors in §1.10.3. Weyl invariance and the full product formula are the two parts of `ComplementaryRootsStatement` relevant here. Passage to twisted bases, being étale over the regular semisimple locus, the Cartier divisor interpretation and comparison with Lie algebra invariants are separate geometric results.
