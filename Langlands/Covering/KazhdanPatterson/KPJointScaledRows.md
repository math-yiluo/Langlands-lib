# Normalized word operators and spectral rows

`RankTwoMoments.ScaledLineRows` records a common factorization of a family of operators on $L^2(X,\mu)$ indexed by the mixed words $l$. For the countable family of unitary lines with parameters $v_i(t)$ write $M_l$ for multiplication by $\operatorname{word}_l(v_i(t))$. The normalization is on the operator side,
$$
s(l) T_l = A^* M_l C.
$$
The local rows $u,w$ of $A,C$ must be square integrable on each cutoff $D_R$. The density $p$ represents $w\overline u$ there in the iterated almost everywhere sense, and must be strongly measurable up to null sets on the product with counting measure times Lebesgue measure.

This is an internal combination of `KPJointLineRows` and `KPJointLineTruncation` for applications in which the test operator carries a word-dependent scalar. The adjoint identity gives `pairing`. For $s(l)\ne 0$, `integral` applies `PeriodCells.diagonal_of_pairing` twice, using the pairing and its multiple by $s(l)^{-1}$. This identifies the scaled cell diagonal with the cell diagonal of the scaled operator almost everywhere. Integrating and using `PeriodCells.integral_diagonal_line` gives
$$
s(l)\int_{D_R}\operatorname{diag} T_l\,d\mu
 = \sum_i\int_{\mathbb R}\operatorname{word}_l(v_i(t))
      \int_{D_R} p(x,i,t)\,d\mu(x)\,dt.
$$

`ScaledLineRows.spectralAsymptotic` assumes all scales nonzero and the omitted volumes tending to zero. It takes an integrable exterior density and a Maass–Selberg expansion for the single unweighted truncation, with the numerator bounds, equality at zero and character condition of `spectralAsymptotic_of_lineTruncation`. The two square bounds imply integrability of $p$ on each cutoff. Substitution into that theorem gives `SpectralAsymptotic` with discrete term zero for the entire normalized family. The construction of the transforms and the truncation expansion are separate hypotheses.
