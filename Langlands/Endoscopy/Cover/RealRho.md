# From real periods to the Cartan ρ-cover

`Langlands.Endoscopy.Cover.RealRhoStatement` specializes the finite-character comparison in T. Kaletha, *Covers of reductive groups and functoriality*, arXiv:2209.14357v2, §2.9, (2.9.1), Corollary 2.9.2, Proposition 2.9.3 and Corollary 2.9.4, pp. 42–43. The discrete extension uses Adams–Vogan, *L-groups, projective representations, and the Langlands classification*, §5, (5.1)–(5.3), pp. 69–70. The explicit square-root description below is a deduction using the definition of `rhoCover` in [InvariantIntegral](../../Representation/RealReductive/InvariantIntegral.md).

## Inputs

Write $H=R.\mathrm{cartanSubgroup}(\mathfrak h)$ in the real reductive group model. The finite set $P$ in the formula for `rhoSquareCharacter` is usually a positive system. Put $\xi_\alpha=R.\mathrm{cartanRootCharacter}(\mathfrak h,\alpha)$ and $\xi_{2\rho}=\prod_{\alpha\in P}\xi_\alpha$. Only the properties specified below are required of $P$ and $\mathfrak h$.

Let $M$ carry the integral action of the group $\Gamma=\{1,\sigma\}$. Take a central topological extension $D$ of $H$ by the discrete coinvariants $M_\Gamma$, with Hausdorff total group $A$. `CartanLogarithms` specifies the classical logarithmic data on a group $Y$ over $A$.

* The open quotient homomorphism $v:Y\to A$ sends each period $p(m)$ to the kernel element $[m]$. Every element of $\ker v$ has the form $p(\sigma m)p(m)^{-1}$.
* Continuous additive logarithms $\ell_\alpha$ on $Y$ satisfy $\exp(\ell_\alpha(y))=\xi_\alpha(D.\mathrm{rightHom}(v(y)))$. On periods, $\ell_\alpha(p(\sigma m))=\pm\ell_{\pi(\alpha)}(p(m))$ for a permutation $\pi$ of $P$.

In the torus interpretation $Y$ is the inverse image of the real points in the universal covering group of the complex torus. The period of a cocharacter $m$ is $2\pi i m$, and evaluation of a root on that period gives $2\pi i\langle\alpha,m\rangle$. With the algebraic Galois action, the relation on periods is $1-\sigma$ as in (2.9.1). Conjugation takes the roots of a positive system to roots with either sign. The analytic presentation and the root logarithms are hypotheses. No square root on $A$ is assumed.

Let $S$ be a central topological extension of $H$ by the compact kernel of `RealKernel`, with locally compact Hausdorff total group $E$. Supply a continuous homomorphism $z:A\to E$ over $H$ inducing `realKernelMap` on the kernels. These are the comparison properties obtained in [RealTorus](RealTorus.md) for the torus inputs there.

## Result

There is a unique continuous character $\chi$ to $\mu_2(\mathbb C)$ of the compact kernel satisfying the following period and cover conditions. Its restriction by `realKernelMap` takes $[m]$ to

$$\prod_{\alpha\in P}\exp(\ell_\alpha(p(m))/2).$$

The finite pushout of $S$ along $\chi$ is isomorphic as a topological group to

$$R.\mathrm{rhoCover}(\mathfrak h,P)=\{(h,u)\in H\times\mathbb C^\times:u^2=\xi_{2\rho}(h)\}.$$

The isomorphism preserves projection and central signs. On the image of $z(v(y))$ its second coordinate is $\prod_{\alpha\in P}\exp(\ell_\alpha(y)/2)$. This specifies the normalization even when the period character is trivial.
