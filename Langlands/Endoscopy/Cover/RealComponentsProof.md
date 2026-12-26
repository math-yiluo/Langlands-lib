# Finite characters and the component group

`Langlands.Endoscopy.Cover.realComponents` proves `RealComponentsStatement`. The argument implements the finite character criterion underlying Kaletha, *Covers of reductive groups and functoriality*, arXiv:2209.14357v2, Proposition 2.9.1 and Appendix A, Fact A.3 and Lemma A.4, using finite quotients directly.

## Recognizing completion

`CompletesPeriods.of_finiteCharacters` treats an abstract abelian group $A$, a compact Hausdorff abelian group $K$ and a homomorphism $f:A\to K$. Assume that restriction along $f$ gives a bijection from continuous characters of $K$ with values in $\mu_n(\mathbb C)$ to all such characters of $A$ for each positive $n$.

Every continuous homomorphism into a discrete group kills $K^\circ$ since the preimage of the identity is clopen. The quotient $C=K/K^\circ$ is totally disconnected. Indeed, every clopen neighborhood of the identity in $K$ contains an open normal subgroup. The corresponding discrete quotient factors through $C$ and kills its identity component. A representative of an element of that component therefore belongs to all these neighborhoods and hence to $K^\circ$ by compactness and the Hausdorff property.

The projected map lifts to a continuous homomorphism $b:\widehat A_{\rm prof}\to C$ by the universal property of profinite completion. For both directions of bijectivity we use the fact that a nonidentity element in a finite abelian group is detected by a character with values in the roots of unity of order dividing its exponent.

* If a point in the kernel has nontrivial projection to a finite quotient of $A$, take such a detecting character. Surjectivity of restriction extends its pullback on $A$ to $K$, hence to $C$ by descent. Its composite with $b$ and the original character on the finite coordinate agree by density of $A$ in its completion, a contradiction.
* The image of $b$ is compact and closed. It is the intersection of the open subgroups containing it. For such a subgroup, any nonidentity element in the finite quotient would yield a nontrivial character on $C$ trivial on the image. Its pullback to $K$ restricts trivially to $A$, contradicting injectivity of restriction.

Compactness and the Hausdorff property give continuity of the inverse. Density gives uniqueness. `realKernel` supplies the finite character hypothesis for `realEmbedding`.

## Injectivity on periods

For a finitely generated integral module, its coinvariants are finitely generated as well. The structure theorem decomposes a finitely generated abelian group into a finite product of integer groups and a finite group. A nonidentity element survives in the finite factor or has a nonzero integer coordinate $z$. In the latter case reduction modulo $|z|+1$ detects it. This proves residual finiteness, so the canonical map to the profinite completion is injective. The isomorphism just constructed gives injectivity after projection to components.
