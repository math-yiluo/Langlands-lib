# Paley–Wiener bounds for division by hyperplane factors

In complex Euclidean coordinates put
$$
w_{r,d,N}(z)=(1+d+\|z\|)^N e^{-r\|\operatorname{Re} z\|}.
$$
Here $r,d\ge 0$ and $N$ is a natural number. `IsSlice r f` means that $f$ is entire and $w_{r,0,N}|f|$ is bounded for every $N$.

`PaleyWienerDivisionStatement` concerns a finite indexed family of nonzero complex linear forms $L_i$ and the polynomials $P_c(z)=\prod_i(L_i(z)-c_i)$.

* For every $N$ there is a constant $C>0$ depending only on the linear forms with their multiplicities, $N$ and $r$. For every choice of shifts $c$, every $d\ge 0$ and entire $q$, a bound $w_{r,d,N}|P_c q|\le A$ implies $w_{r,d,N}|q|\le CA$. Repetitions are allowed.
* Suppose that for each ordered pair of different indices $i,j$ there is a vector $v$ with $L_i(v)=1$ and $L_j(v)=0$. If `IsSlice r f` and $f$ vanishes on every hyperplane $L_i(z)=c_i$, there is a $q$ with `IsSlice r q` and $P_c q=f$.

The estimate specializes the division principle of Clozel–Delorme, *Le théorème de Paley–Wiener invariant pour les groupes de Lie réductifs II*, Lemma B.1(ii), p. 219, to products of affine factors. The formulation makes uniformity in $d$ and the shifts explicit at each degree. The second part combines it with holomorphic division along distinct nonparallel hyperplanes. This is the kind of division needed for alternating numerators in Lemma C.1, pp. 221–222, and for invariant extension as in Delorme–Mezo, §8.1, Lemma 9 and Appendix, Corollary 1. Such extensions arise in the compact type argument of Mœglin–Waldspurger, vol. 1, IV.3.4.
