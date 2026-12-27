# Ordinary matrix realization and twisted traces on one block

`SliceBlock` consists of parameter slices $D_r$ as in `TwistedSlices`, Hilbert representations $\pi_x$ of $G$ for all parameters $x$, and twisted operators $\widetilde\pi_{r,x}$ for $x\in D_r$. These operators have the left and right covariance of an $\omega$-representation. The block has linear evaluations on tests which agree on each slice with the twisted trace in the chart at $\delta$ for a left invariant measure $\mu$. It selects a compact type $\tau_\beta$ for each character $\beta$ of the finite abelian group $R$.

`HasMatrixType` requires the following data for $\beta$. There is a common positive integer $n$ and, for each $x$, an isometry $i_x$ of $\mathbb C^n$ onto the full $\tau_\beta$-isotypic space of $\pi_x$, together with a linear map $j_x$ into the representation space. On $D_r$ these satisfy
$$
\widetilde\pi_{r,x}(\delta)i_x=\beta(r)j_x.
$$
For every scalar function $g$ satisfying `IsCoefficient` for $\beta$, there must be a test $f$ of left type $\tau_\beta$ with
$$
\int_G f(k\delta)\,\pi_x(k)j_x v\,d\mu(k)=g(x)i_x v
$$
for every $x$ and every $v\in\mathbb C^n$. The integral in Lean is over the top subgroup with the induced measure. This is a condition on the ordinary action on specified input vectors.

Under this hypothesis for all $\beta$, `SliceBlockStatement` gives a test of left type $\tau_\beta$ with twisted trace $\beta(r)g(x)$ on every slice. It also gives a single test realizing any `Compatible` family on all the slices, with left types in the finite set of chosen $\tau_\beta$.

This is a version of the passage from (8.7) to (8.6) and Proposition 4 in Delorme–Mezo, *A twisted invariant Paley–Wiener theorem*, §8.5, pp. 373–374, for the compact type argument of Mœglin–Waldspurger, vol. 1, IV.3.4. In the multiplicity one setting, $i_x$ represents the original minimal type and $j_x$ represents its transform. The scalar matrices in (8.7) suffice after dividing the test by $n$. There is no radius or right type assertion here. The theorem assumes ordinary matrix realization and does not supply that Paley–Wiener theorem.
