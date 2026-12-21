# Unitary conjugation in the normalizer

`exists_normalizer_conj_unitary` concerns a closed complex matrix subgroup $G$ cut out by polynomial equations in entries and inverse entries and stable under conjugate transpose. Suppose $d^m=1$ with $m>0$ and $d G d^{-1}\subseteq G$. The theorem finds an invertible matrix $a$ normalizing $G$ for which $a^{-1} d a$ is unitary. This is a reduction to the compact case for the endoscopic kernel calculation.

## The normalizer

Membership in the normalizer $N$ amounts to the two inclusions $aGa^{-1}\subseteq G$ and $a^{-1}Ga\subseteq G$. For each $g\in G$, the two conjugation maps in $a$ are continuous. Intersecting their preimages of $G$ over $g$ proves that $N$ is closed. Applying conjugate transpose to the two inclusions, with $g^*$ in place of $g$, exchanges the two conditions and proves stability of $N$ under conjugate transpose.

`Langlands.Group.FormSelfAdjointMean.isPolynomiallyDefined_normalizer` supplies polynomial equations for $N$. It applies directly to the given polynomial presentation of $G$.

## The finite cyclic subgroup

Conjugation by each nonnegative power of $d$ carries $G$ into itself, by induction. Finite order makes the powers and integer powers coincide, so in particular the inverse also preserves $G$. Thus $d\in N$ and the finite cyclic subgroup it generates is a compact subgroup of $N$.

Apply `Langlands.Group.PolynomialStarCompactConjugacy.exists_conj_unitary` to $N$ and this compact subgroup. The conjugating element belongs to $N$ and its unitary conjugation property applies in particular to the generator $d$.
