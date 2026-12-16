# Weyl invariance and the signed square of the complementary product

`Langlands.Ngo.complementaryRoots` proves [the complementary roots statement](ComplementaryRoots.md). Let $G$ and $H$ be the two root data on the same paired groups, with all root and coroot pairs of $H$ among those of $G$. Write $C=\Phi_G\setminus\Phi_H$. For a choice $S$ of one representative of every opposite pair in $C$ and an additive map $f$ from the character group to a commutative ring, put

$$R_S=\prod_{x\in S}f(x).$$

## Reflections and representatives

The formula $r_\alpha(x)=x-\langle x,\alpha^\vee\rangle\alpha$ shows that each reflection of $H$ agrees on characters with the corresponding reflection of $G$. Induction on products of generators gives an ambient Weyl element with the same action for every element of $W_H$.

Both root sets are closed under negation. No root equals its negative, by `RootPairing.ne_neg` and `RootPairing.root_eq_neg_iff` over the integers. Fix any linear order on the character group and keep the $x\in C$ with $x<-x$. This gives the required finite set of representatives. The order plays no further role.

For two choices $S,T$, negation exchanges $S\setminus T$ and $T\setminus S$ bijectively. Splitting both products at $S\cap T$ and using $f(-x)=-f(x)$ gives

$$R_T=(-1)^{|S\setminus T|} R_S.$$

## Pairing the sign changes

Take a reflection $r=r_\alpha$ of $H$. It preserves both root sets and commutes with negation, so $T=rS$ is another choice. Since $r$ exchanges $S$ and $T$, it sends $S\setminus T$ to $T\setminus S$. Thus $x\mapsto -r(x)$ is an involution of $S\setminus T$.

A fixed point would satisfy $2x=\langle x,\alpha^\vee\rangle\alpha$. The coefficient $2$ is nonzero in $\mathbb Z$, so this gives a linear dependence between two ambient roots. Reducedness of $G$ forces $x=\pm\alpha$, contradicting $x\notin\Phi_H$. Applying `Finset.prod_involution` to the constant factor $-1$ now pairs all signs, giving $R_T=R_S$. Reindexing along $r$ gives the desired equality for a generator.

`RootPairing.weylGroup.induction` extends this to all $w\in W_H$. For a product $uv$, first apply invariance under $v$ to the additive map $x\mapsto f(u x)$, then apply invariance under $u$ to $f$.

## The full product

The root embeddings identify the two indexed products with products over finite sets of roots. Split the ambient set into the subsystem and the disjoint sets $S$ and $-S$. Negation contributes one minus sign per representative, so

$$\prod_{\alpha\in\Phi_G}f(\alpha)
=\left(\prod_{\beta\in\Phi_H}f(\beta)\right)(-1)^{|S|} R_S^2.$$

The proof uses no cancellation. It applies even if root evaluations vanish or the ring has zero divisors.

## Source and scope

Ngô Bảo Châu, [*Le lemme fondamental pour les algèbres de Lie*](https://doi.org/10.1007/s10240-010-0026-7), Publ. Math. IHÉS **111** (2010), Lemma 1.10.2 and §1.10.3, printed pp. 20–21, takes $f(\alpha)=d\alpha$ and compares the determinants of the reflection representations. The involution above proves the sign identity directly on the lattice. The square formula gives the product calculation behind the multiplicity two in §1.10.3. Descent and the geometric divisor identity lie outside this theorem.
