# Compact cohomology of a product cover

Ngô, *Le lemme fondamental pour les algèbres de Lie*, printed p. 132, points out the use of the product formula for the freeness argument in §7.5. `ProductCoverStatement` gives a comparison relevant to this approach in the case of a finite étale Galois cover by a proper product. It combines external cup products with finite étale descent degree by degree.

Let $K$ be separably closed of positive characteristic different from $\ell$ and put $F=\overline{\mathbf Q}_\ell$. Write $H_c(U)=\bigoplus_{i\in\mathbf Z} H_c^i(U,F)$. Fix proper $K$-schemes $X,Y,Z$ and projections $p,q$ presenting $Z$ as their product $X\times_KY$. There is a linear equivalence

$$
e\colon T=H_c(X)\otimes_F H_c(Y)\longrightarrow H_c(Z).
$$

`IsCompactExternal` means that under the proper comparisons on all three spaces, $e(x\otimes y)=p^*x\smile q^*y$ in that order.

For every finite étale surjection $r\colon Z\to M$ to a separated finite type $K$-scheme, let a finite group $\Gamma$ act by automorphisms $a_g$ over $M$ with $a_h\circ a_g=a_{gh}$, satisfying `ProEtale.IsGaloisAction` on the underlying schemes. There is a representation $\rho$ on $T$ and a linear equivalence $s\colon H_c(M)\to T^\Gamma$ such that $e(s(v))=r^*v$ and $e(\rho(g)z)=a_g^*e(z)$. If $a_g$ acts on the factors by proper maps $b,c$, then $\rho(g)(x\otimes y)=b^*x\otimes c^*y$.

The result assumes the cover and the Galois action. Compatibility with the cap product is a separate condition.
