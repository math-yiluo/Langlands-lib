# Central scalar in the unitary tensor model

Let $E/F$ be a quadratic extension of p-adic fields. Consider a standard Levi of a quasi-split unitary group, with inducing representation $\pi$ in the block tensor model of general linear representations $\tau_k$ and a residual unitary representation $\sigma$. Use the standard frame with a realization of the split central cocharacters over a field mapping into $E$.

`UnitaryCentralScalarStatement` is a conditional central character calculation. Take a full general linear correspondence over $E$, a homomorphism $f$ from its Weil group into a topological group $D$, and a Weil element $w$ with reciprocity value $-1$. Suppose a torus character $T$ on the absolute cocharacter lattice has the following property. For each index of an initial general linear block $k$ there is a parameter $\phi$ of $\tau_k$ under the Artin normalization through $f$ for which $\phi(f(w),1)$ has `GLBlocks.Coordinates` for $T$ and the signed block of that index. This predicate permits products, conjugations and inverses of triangular matrices with specified diagonal weights.

Then for every split central cocharacter $y$ and every vector $v$,

$$\pi(y(-1))v=T(y)v.$$

This step in the unitary lift comparison of AGIKMS, Appendix A.6, Lemma A.6.1, uses the determinant relation on each general linear factor. Reversal negates a signed block and preserves its evaluation at minus one. The residual coordinates vanish on the split centre. The statement leaves the construction of the torus and the coordinates from the Weil parameter separate.
