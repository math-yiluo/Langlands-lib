# Elliptic spectral coefficients on affine subspaces

Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue* II, IX.8.4 (1)–(3), printed pp. 1118–1119, convert an expansion over discrete classes into one over elliptic pairs and affine subspaces. `AffineSpectrumStatement` isolates the change of variables, grouping and symmetrization in that conversion. It allows a parameter $a$ in a type `T` for applications with an auxiliary test function as on pp. 1120–1121.

## Input and normalization

For $f$ in `F` (the intended domain is $I(\tilde G(\mathbb R),\omega,K)$), write $b=(\tilde L,\tilde\pi)$ for a discrete index and $i=(\tilde R,\tilde\sigma,H)$ for an elliptic index with affine space. In `AffineSpectrum` the index type is `H`, and `X i` models the affine space itself. `Decomposition` gives the discrete indices, their twist spaces `Y b` and a choice $p(b)$ of elliptic index via (1). Finite fibers of $p$ are assumed, as justified in the intended situation by (2), whose finiteness argument is isolated in `DiscreteInductionStatement`.

Use $\chi_b(f,y)=I^{\tilde L}(\tilde\pi_y,f^{\tilde L,\omega})$ and $\chi_i(f,x)=I^{\tilde R}(\tilde\sigma_x,f^{\tilde R,\omega})$ to interpret the two character evaluations. For $p(b)=i$, `coord` is the change back to discrete coordinates, $q_{ib}(x)=x-\nu$ for the shift of (1). With fixed compatible Haar measures this is a measure-preserving measurable equivalence. The induction identity $\chi_b(f,q_{ib}x)=c_b\chi_i(f,x)$ is a hypothesis. The Weyl group acts by measure-preserving changes of coordinates $x\mapsto gx$ over $i\mapsto gi$. The field `z` denotes the multiplier on the character evaluations, with
\[
 \chi_{gi}(f,gx)=z(g,i)\chi_i(f,x),\qquad
 z(gk,i)=z(k,i)z(g,ki).
\]
These identities are inputs about the constant terms and choices of representatives.

Write $g(\tilde\sigma)=r(g,i)\tilde\sigma_g$ as on p. 1119. Transport of the entire distribution preserves the evaluation by IX.5.6 (1), printed p. 1071. The trace is linear in the lift, as in volume I, IV.1.2, pp. 427, 429 and IV.1.4 (2), p. 433. Thus $r(g,i)\chi_{gi}(f,gx)=\chi_i(f,x)$ and the multiplier to use for these traces is $z(g,i)=r(g,i)^{-1}$. The pairing in $J$ is bilinear, without conjugating the character. Equation (3) on p. 1119 literally uses $r$ where the coefficient identity below uses $r^{-1}$. For choices with $r^2=1$ throughout, the two formulas agree. In general the construction uses the inverse required by linear trace covariance.

## Conversion

Given $\phi_{a,b}$, `collect` and `convert` form
\[
 u_{a,i}(x)=\sum_{p(b)=i}c_b\phi_{a,b}(q_{ib}x),\qquad
 v_{a,i}(x)=|W|^{-1}\sum_{g\in W} z(g,i)u_{a,gi}(gx).
\]
If the discrete integrands are integrable and the first series below converges to $J(a,f)$ in the sense of `HasSum`, the transformed integrands are integrable and the second series converges to the same value,
\[
 \sum_b\int_{Y_b}\phi_{a,b}(y)\chi_b(f,y)\,d\nu_b(y)
 =J(a,f)=\sum_i\int_{X_i}v_{a,i}(x)\chi_i(f,x)\,d\mu_i(x).
\]
Moreover $v_{a,i}(x)=z(g,i)v_{a,gi}(gx)$, with the multiplier convention just explained. Each family $(a,x)\mapsto v_{a,i}(x)$ belongs to a prescribed complex submodule $C_i$ if the individual pulled coefficients belong to it and pullback by $g$ maps $C_{gi}$ into $C_i$. This records preservation of linear regularity conditions. The analytic verification of these conditions (such as smoothness and polynomial growth), convergence of the input expansion, and separation of symmetric coefficients by test functions lie outside this statement.
