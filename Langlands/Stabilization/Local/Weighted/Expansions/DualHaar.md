# Dual Haar measure for restriction

Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 1, III.2.4, p. 328, use the measure on the unitary dual of $D(F)$ dual to the chosen Haar measure on $D(F)$ in (1). `DualHaarStatement` supplies the compact open normalization and the corresponding orthogonality identity for a second countable totally disconnected locally compact Hausdorff abelian group $D$.

For an open subgroup $K$, `dualLevel K` is the subgroup $K^\perp$ of continuous circle-valued characters whose restriction to $K$ is trivial. For Haar measures $\mu$ on $D$ and $\nu$ on its Pontryagin dual, `IsDualHaar` specifies the normalization
$$
\mu(K)\nu(K^\perp)=1
$$
for every compact open $K$. The statement gives existence of such a Haar measure $\nu$. It asserts that $K^\perp$ is compact open for compact open $K$ and that for any such normalized $\nu$,
$$
\int_{K^\perp}\kappa(x)\,d\nu(\kappa)=\mu(K)^{-1}\mathbf 1_K(x).
$$
With $x=q(h)d^{-1}$ this picks out $q(h)\in dK$ with the inverse volume factor used in Fourier restriction. The assertion concerns the dual group and its Haar normalization independently of representation traces.
