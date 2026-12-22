# Weights of Artin factors above minus one

`PadicArtinWeightsStatement` is a p-adic change of convention for the determinant calculation in AGIKMS v3, Appendix A.6, Lemma A.6.1 (used for §1.7, Proposition 1.7.2). It relates the Library's `artinFactorPair` to `LiftScalar.HasWeights`. The archimedean case is separate.

Fix a p-adic field $F$ and a common-closure reciprocity family $e$. For a finite extension $E$ and $w$ in its Weil subgroup mapping to $-1$ under $e$, the geometric norm diagonal at $w^{-1}$ is the identity. In the bottom extension, the underlying inverse lift also maps to $-1$ under the corresponding base reciprocity candidate.

Let $\phi$ be a general linear L-parameter on this Weil subgroup with Deligne factor. Suppose $\phi(w^{-1},1)=CUC^{-1}$ with $U$ upper triangular. Let $s$ be a finite subset of an additive abelian group and let $\tau$ be a character of that group with values in $\mathbb C^\times$. If a bijection $f$ from the coordinate indices to $s$ gives $U_{ii}=\tau(f(i))$, the Weil operator at $w$ of `artinFactorPair` has an upper triangular basis with diagonal labelled by $s$ and the same character. The order of the labels may change. The inverse lift accounts for the contragredient in the Artin convention. This statement requires triangular coordinates only for the indicated element.
