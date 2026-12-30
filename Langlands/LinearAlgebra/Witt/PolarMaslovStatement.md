# The three differences in a polarization

`Langlands.Witt.PolarMaslov` states Fintzen–Kaletha, arXiv:2611.31396v1, Appendix A.2, Lemma A.2.4, p. 76. Work over a field of characteristic different from two with a finite-dimensional space $X$ and the symplectic pairing $\beta(x)-\alpha(y)$ on $(x,\alpha),(y,\beta)$ in $X\times X^*$.

Take any three pairs $(E_i,b_i)$ of subspaces and symmetric forms as in Lemma A.2.1. Write $L_i$ for the corresponding subspaces of the polarized space and $q_i(x)=b_i(x,x)$. The formula is
\[
\tau(L_1,L_2,L_3)=[(q_2-q_1)|_{E_1\cap E_2}]+[(q_3-q_2)|_{E_2\cap E_3}]+[(q_1-q_3)|_{E_3\cap E_1}].
\]
Each difference is formed on the indicated intersection **before** passing to its Witt class. The forms, their differences and the cyclic form may all be singular.

The module states this formula and proves its transport `PolarMaslov.of_equiv` conditional on the displayed formula. For symplectic coordinates on a polarized space taking the three subspaces to these $L_i$, `maslov_map` preserves the class, and substitution gives the same result in the original space.
