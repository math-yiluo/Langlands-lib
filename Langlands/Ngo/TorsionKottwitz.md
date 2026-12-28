# Kottwitz classes of torsion points

`TorsionKottwitzStatement` is an internal criterion motivated by the map from central components to inertia coinvariants in Ngô, *Le lemme fondamental pour les algèbres de Lie*, Proposition 3.9.7, p. 53, and by the character restriction in Proposition 8.2.7. Its ingredients are the norm characterization in `Geometry.Building.Kottwitz.TorusMap` and the vanishing of Tate cohomology of the multiplicative group over a field of dimension at most one, as used in `Geometry.Building.Kottwitz.TorusNormCohomology`.

Let $J$ be a torus over a nonarchimedean local field $F$, let $U$ be the maximal unramified extension in a separable closure, and take a finite Galois splitting extension $L/U$ there. Write $G=\operatorname{Gal}(L/U)$ and $Y=X_*(J_L)$. Let $b\in J(U)$ become $y(\zeta)$ in $J(L)$ for $y\in Y$ and a $G$-fixed $\zeta\in L^\times$ with $\zeta^n=1$ and $n>0$.

For any subgroup $H$ of the geometric inertia coinvariants, assume that every $\sigma\in G$ admits $d_\sigma\in Y$ with

$$
n d_\sigma=\sigma y-y,\qquad [d_\sigma]_I\in H.
$$

Here brackets mean extension to the separable closure followed by projection to inertia coinvariants. Then $\kappa_J(b)\in H$. One can take $H$ to be a character kernel. The criterion does not require cyclicity of $G$ or exact order $n$ for $\zeta$. To use it on an integral centralizer one must still supply suitable representatives and verify the conditions on their cocharacters.
