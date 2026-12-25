# Comparing the volumes of a compact open set and its conjugate

`exponentialModulus` proves `ExponentialModulusStatement`. Choose Borel
structures and Haar measures $\mu$ on $G$ and $\nu$ on $Y$. The compact
open exhaustion of a finite-dimensional local vector space supplies a
lattice. By `exponentialLeftHaar` there are $c>0$ and a neighborhood $V$
of zero inside the chart such that $c\mu(e(S))=\nu(S)$ for every compact
open $S\subset V$.

Take a compact open subgroup $U\subset V\cap T^{-1}V$. The exponential
commutes with conjugation by the unit $\rho(g)$ by `map_exp_sub_one`
applied to the inner algebra automorphism. Faithfulness gives
$e(TU)=ge(U)g^{-1}$. Hence `measure_conj_image` and the same value of $c$
on both sets give
$$
\Delta_G(g)\nu(U)=\nu(TU).
$$
On the other hand `map_inverse_linear` applies `map_linearEquiv_addHaar`
to $T^{-1}$, giving $(T^{-1})_*\nu=|\det T|_F\nu$. Thus the right side
is $|\det T|_F\nu(U)$. The subgroup is nonempty, open and compact, so
its real volume is positive and can be cancelled.
