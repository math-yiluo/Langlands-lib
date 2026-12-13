# Tensor translation for one real segment

`SingleTranslation.realSingleSegmentTranslation` gives the cohomological projection used in the argument for (13) on p. 631 of Mœglin–Waldspurger, *Le spectre résiduel de GL(n)*, I.7. It takes the two cohomological realizations as hypotheses. It concerns a finite exterior tensor containing the extremal line and does not identify any irreducible tensor factor.

Take $r>0$, $m\in\mathbb N$, $t\ge 0$, and the paired grading $+1,-1$ on two consecutive blocks of size $r$, exchanged by the real structure. Suppose the parabolic and its projection have the prescribed triangular and block diagonal matrix descriptions. Let $D$ be a line whose Lie action is the pullback of a Levi Lie character with constant diagonal values $c_0,c_1$ on the two blocks. Write $b$ for the real upper endpoint and assume

$$
\operatorname{Re} c_0=b-t-m+\tfrac12,\qquad
\operatorname{Re} c_1=b+t+m-r+\tfrac12.
$$

Let $X,H$ be induced in a common degree from $D$ and from $D$ tensored with `realSegmentExtremalCoefficient` respectively. The exterior tensor $F$ uses $m$ copies of the degree $r$ exterior power paired with its dual. Then $H$ splits off from $X\otimes F$ as the full generalized character space for the normalized parameter with entries $c_0+m-\rho_i$ and $c_1-m-\rho_i$ on the respective blocks. Here $\rho_i=(2r-1)/2-i$ with zero-based indices.

The proof uses the two halves as the exterior subsets. Their extremal grading is exactly the paired grading. Read the second block backwards and then the first backwards. After subtracting $\rho$, the real base strings descend from $b+t+m$ and $b-t-m$ and the corrections are $-m$ and $m$. The equivalence `padded` inserts two auxiliary singleton coordinates of value $b$ with zero correction between the strings. This gives `RealSegmentTranslationData` with inner length one and inner parameters zero. The result follows from `realSegmentTensorProjection_extremal`.
