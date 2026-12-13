# Integral opposite factors and the height on a simple root group

This is the group-theoretic part of the shell computation motivated by Casselman (1980), *The unramified principal series of p-adic groups I*, §1, pp. 389–390, and §3, proof of Lemma 3.2, pp. 398–399. It gives the interface between integral root geometry and `SimpleRootBallRecursion`.

Write $n$ for a representative of the simple reflection and $c$ for its indexed coroot. `Factor` records $n^{-1}x=pv$ with $p$ in the Borel, projected valuation $mc$, and $v$ in both the opposite unipotent and a specified subgroup. In `factor_of_pair` the identity $n^{-1}axb=t$ gives such a factorization by moving $a^{-1}$ past $n^{-1}$ and leaving $b^{-1}$ on the right.

For $t$ in the torus pairing to two with the indexed root, the reflection formula gives a valuation difference of $2c$ between $t$ and $n^{-1}tn$. Thus `factor_step` raises the height by two under $x\mapsto t^{-1}xt$, provided inverse conjugation preserves integral opposite points. An integral Borel element projects to valuation zero. This excludes integral points from height-one factorizations since the root evaluates to two on $c$.

In `factor_right` a right translation by an integral positive unipotent moves the opposite congruence factor across that translation by normality. The integral opposite cell then splits the remaining congruence point into an integral Borel factor and an integral opposite factor. This preserves the valuation.

`of_geometry` forms the first ball as the preimage of the congruence subgroup under conjugation by $t$. Distinct residues of integral long-root points have images in distinct integral cosets, since the image of their difference in the group would otherwise be both integral and of height one. The index calculation and `cover_first` exhaust the cosets. Right translation now gives the entire first shell. A primitive integral factorization followed by `factor_step` gives the second shell. Further shells follow by recursion, and integral points themselves use the trivial Borel factor.
