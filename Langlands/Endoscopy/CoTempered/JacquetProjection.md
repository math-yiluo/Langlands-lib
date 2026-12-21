# From a projected Jacquet word to a parabolic embedding

`JacquetProjectionStatement` is a derived form of the adjunction argument for the ordered inductions in AGIKMS, [arXiv:2410.13504v3](https://arxiv.org/abs/2410.13504v3), §7.6, p. 132, with the Jacquet conventions of Appendix C.2. The point is to use a word supported on one residual class even when the multiplicity exceeds one.

For an irreducible class $\pi$ and ordered residual multiplicities `word`, `JacquetProjection.Data` specifies a parabolic decomposition with closed unimodular radical, a finite-length quotient $Q$ of the normalized Jacquet module and a linear map restoring the fixed GL factors to the multiplicities. Its output on the word is the composition factor sum of $Q$. On the terminal label $z$ of multiplicity one it gives the class of the irreducible Levi representation $\tau$. An equivalence identifies the normalized induction of $\tau$ with the specified induction $D$.

If the word is $n[z]$ with $n>0$, then the space of intertwining maps from $\pi$ to $D$ is nonzero. Since the source is irreducible, this gives an embedding. The quotient map and the identification of composition factors are assumptions. In particular this statement does not turn a general Jacquet subquotient into a quotient.
