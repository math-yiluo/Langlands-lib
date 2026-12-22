# Stalk coordinates of a perverse splitting

`StalkRowsStatement` expresses the degeneration used in Ngô, *Le lemme fondamental pour les algèbres de Lie*, §§7.6.3–7.6.5 (pp. 126–127), in coordinates suited to a matrix calculation. It starts with `VanishingSteps` for the geometric complex, the input of `PerverseSplittingStatement`. The conclusion also applies over a finite field if that splitting hypothesis holds there.

Let $X$ be a Noetherian finite type scheme over a finite field or an algebraic closure of one, with $\ell$ invertible, and fix a middle cut and $C\in D^b_c(X)$. Write $B_n={}^pH^n(C)$. If the successive perverse connecting maps vanish, there are inclusions $a_n:B_n[-n]\to C$ and projections $b_n:C\to B_n[-n]$. In `PerverseSum`, $b_t a_n$ is the identity for $t=n$ and zero otherwise. The projections vanish outside some interval $[l,r]$ and $\sum_{n=l}^r a_n b_n=1$.

For every point $x$, the same family yields a linear equivalence
\[
 e_x:\bigoplus_m H^m(C)_x \simeq \bigoplus_i\bigoplus_n H^{-i}(B_n)_x
\]
on geometric stalks. In `StalkRowCoordinates`, for $m=n-i$ the inverse on cell $(i,n)$ is induced by $a_n$ and lands in degree $m$. On an input of degree $m$, the projection to row $i$ is induced by $b_n$ and lies entirely in column $n$. The identifications `cellShift` in these formulas use $H^m(B_n[-n])_x\simeq H^{-i}(B_n)_x$. No compatibility of this splitting with the action of an exterior algebra is assumed or asserted.
