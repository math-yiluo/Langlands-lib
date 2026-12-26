# Proof of the abstract norm quotient

`Langlands.Endoscopy.TwistedTransferFactor.torusQuotient` proves [TorusQuotientStatement](TorusQuotient.md): the character description, universal property and geometric exactness of the norm projection of Kottwitz–Shelstad (KS) §3.2.

## Hypotheses used

The field $K$ is algebraically closed, of any characteristic. $T$ and $U$ are commutative group schemes over $K$ that are split tori, $a$ is an automorphism of $T$, and $f\colon X^*(U)\to X^*(T)$ is an additive map satisfying `InvariantLatticeMap a f`: $f$ is injective and its image is exactly the set of characters $\chi$ with $\chi\circ a=\chi$. Write $a^*\chi=\chi\circ a$. The split torus hypotheses enter through character duality; algebraic closedness enters only in the two statements about points.

## Factorization of morphisms

By [duality for maps into split tori](../../GroupScheme/Torus/CharacterMapHom.md) (`IsSplitTorus.existsUnique_hom_of_characterMap`), there is a unique morphism $\xi\colon T\to U$ with $\xi^*\chi=f(\chi)$ for every $\chi\in X^*(U)$; this gives existence and uniqueness of the morphism in the statement. Every $f(\chi)$ is $a$-fixed, so $(\xi\circ a)^*\chi=a^*f(\chi)=f(\chi)=\xi^*\chi$, and `IsSplitTorus.hom_ext_of_characters` for the split torus $U$ gives $\xi\circ a=\xi$.

For the universal property (`quotient_universal`), let $V$ be a split torus and $g\colon T\to V$ with $g\circ a=g$. Each $g^*\chi$ is then $a$-fixed, hence equals $f(P\chi)$ for a unique $P\chi\in X^*(U)$. Injectivity of $f$ makes $P$ additive. Duality for $V$ gives a unique $j\colon U\to V$ with $j^*=P$. Then $(j\circ\xi)^*=f\circ P=g^*$, so $j\circ\xi=g$ by character extensionality for $V$; conversely, any $k$ with $k\circ\xi=g$ satisfies $f(k^*\chi)=g^*\chi$, so $k^*=P$ by injectivity of $f$ and $k=j$. This part does not use algebraic closedness.

## Exactness on points

Evaluation of characters (`characterLattice.pointCharactersEquiv`) identifies $T(K)$ with the group of homomorphisms $X^*(T)\to K^\times$, and likewise for $U$. Under this identification the map on points induced by $\xi$ is precomposition with $\xi^*=f$ (`characterLattice.pointCharacters_comp_hom`).

The extension step `factor_extend` says: for an additive map $d\colon A\to B$ of abelian groups and a homomorphism $l\colon A\to K^\times$ trivial on $\ker d$, there is $m\colon B\to K^\times$ with $m\circ d=l$. Indeed $l$ descends to the image of $d$, and it extends to $B$ by Baer's criterion, because $K^\times$ is divisible for $K$ algebraically closed (`CommutatorTwistModel.divisibleBy_additive_units`).

**Surjectivity.** For $u\in U(K)$, apply the extension step to $d=f$, which is injective, and to evaluation at $u$. The resulting homomorphism $X^*(T)\to K^\times$ is a point $s\in T(K)$ with $\chi(\xi(s))=f(\chi)(s)=\chi(u)$ for all $\chi$, so $\xi(s)=u$.

**Kernel.** Take $d=1-a^*$ on $X^*(T)$, so $\ker d$ is the set of fixed characters, which is the image of $f$. If $\xi(t)=1$, then $f(\psi)(t)=\psi(\xi(t))=1$, so evaluation at $t$ is trivial on $\ker d$. The extension step yields $s\in T(K)$ with $(\chi-a^*\chi)(s)=\chi(t)$ for every character, that is $\chi(s\,a(s)^{-1})=\chi(t)$, hence $t=s\,a(s)^{-1}$. Conversely each $f(\chi)$ is $a$-fixed, so $\chi(\xi(s\,a(s)^{-1}))=f(\chi)(s)\,f(\chi)(a(s))^{-1}=1$ for all $\chi$, and $\xi(s\,a(s)^{-1})=1$.

## Source

- `kottwitz-shelstad-1999-foundations-twisted-endoscopy`, SHA-256 `1363bde68b000fe9dbd8677e6da5cc65cf28449abb4f026b34dbde8c3068d6f3`, §§3.2–3.3 pp. 26–27, the abstract norm for abelian groups and the torus identification before (3.3.1). The character-lattice argument above is the Library's proof of the statement in [TorusQuotient](TorusQuotient.md).
