# Product identity for a system of functions on centralizers

`TwistedProductLaws` gives the product identity in the proof of Mœglin–Waldspurger, volume 1, II.1.9(4), p. 210, and the limit, comparison and error estimate in (4)–(6), pp. 210–211. It works in root coordinates for the scaled and ordinary centralizer corrections of `TwistedCorrection`.

Let $a$ be a Levi flat of the ambient root set $R$. Let $T,U$ denote the scaled and ordinary lists of roots of the semisimple centralizer, with vectors $\rho,\tau$ on their respective root lines. Write $r_t,r^0_t$ for the corresponding correction families and $c_t$ for their quotient. For a Levi flat $L\subseteq a$, let $V_L$ consist of the ambient roots vanishing on $L$. For $L\subseteq K\subseteq a$ put

$$w_t(K,L)=\operatorname{familyZeroValue}_{V_L,K}
   (\operatorname{inducedFamily}_{V_L,K,a}(r^0_t)).$$

Thus the ordinary coefficient is evaluated after restriction to the spectral parameters of $K$. For every parameter $t$, with the conventions of `rationalBase` and `rootCorrection`,

$$\operatorname{leviCorrection}_{R,a,L}(r_t)
=\sum_{K\supseteq L}\operatorname{leviCorrection}_{R,a,K}(c_t)\,w_t(K,L),$$

where $K$ runs over Levi flats inside $a$.

For the limiting assertion assume the rational character coordinates on nonzero restrictions are nonzero and homogeneous on the indicated positive rational rays. Assume also that the vector sums on each positive rational ray agree for $T$ and $U$, as in II.1.8(8). Use the filter near one off the two sets of rational walls. Suppose the ordinary sums $\sum_{L\subseteq K} w_t(K,L) J(t,L)$ have limiting values $J_0(K)$ with the error estimate of II.1.7(12) for a common positive exponent $s$ and an eventually nonnegative scale tending to zero. Then the filter is nontrivial and the corrected sum has limit

$$\sum_K\operatorname{leviCorrection}_{R,a,K}(c_1)\,J_0(K),$$

where $c_1$ is `twistedComparisonAtOne`. The same expression equals `correctedLimit` and the error has the same exponent $s$. Here $J$ and $J_0$ are scalar inputs. In the application they are the general-position orbital integral and the ordinary integral of the induced distribution.
