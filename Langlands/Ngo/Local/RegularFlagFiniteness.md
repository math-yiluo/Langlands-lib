# Classical flags over the regular locus

Let $G$ be a split pinned affine group in `GoodCharacteristic` over an
algebraically closed field $k$. Use the positive Borel $B$ of the
pinning, and an action representing the adjoint representation. For a
regular $X$ in the Lie algebra, `RegularFlagFinitenessStatement` asserts
that the flags
$$
\{gB(k)\mid \operatorname{Ad}(g^{-1})X\in\operatorname{Lie}(B)\}
$$
form a finite set. Lean asks for a finite list of representatives
whose cosets cover the indicated set. A representative in that list is
allowed to be redundant.

This is the classical geometric point assertion used over the regular
locus in Ngô, *Le lemme fondamental pour les algèbres de Lie*, proof of
Proposition 3.7.1 on p. 47. A flag above a fixed Springer lattice
amounts to a Borel containing the reduction of the conjugated section.
The statement concerns the geometric flags only and makes no assertion
of scheme-theoretic finiteness of a relative morphism. The toral parts
of the Borel tangents have finitely many possibilities by the finite
toral cover. Uniqueness of a flag for a given toral part can be studied
by perturbing two Borel tangents in a common toral direction, as in the
centralizer argument of Ngô, Lemma 2.4.3.
