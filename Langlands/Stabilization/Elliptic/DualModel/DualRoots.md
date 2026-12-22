# Roots of the matrix dual group as weights of polynomial one-parameter subgroups

`isDualRoot_iff` characterizes the coroots of `D` in the matrix coordinates of the induced
representation $\rho$ = `rep D φ`. For $y\in Y$ the following are equivalent:

- $y\neq 0$, and some injective additive curve $u:\mathbb C\to\mathrm{GL}_N(\mathbb C)$ with
  values in $\rho(\widehat G)$ and polynomial entries satisfies
  $\rho(\kappa)u(r)\rho(\kappa)^{-1}=u(\kappa(y)r)$ for every point $\kappa$ of the dual torus;
- $y$ lies in the range of `D.datum.coroot`.

This is the matrix condition of `Elliptic.IsDualRoot` for the embedding $\rho\circ$
`dualSection`.

The reverse direction is `exists_rootCurve` together with `RootPairing.ne_zero'`. For the
forward direction, write $u(r)=\rho(h(r))$. The map $h$ is additive since $\rho$ is
injective. The block at $q=1$ of $\rho(h(r))$ is the Chevalley matrix of $h(r)$
(`rep_apply_one`), so $r\mapsto$ `mat D (h r)` is an injective polynomial curve in the
Chevalley coordinates satisfying the same torus relation. Then `coroot_of_curve` of `Tangent`
applies.
