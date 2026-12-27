# Compact tests with fixed outer factors

The integrated actions used for ordinary spectral evaluation in
Arthur, *A stable trace formula I*, §§1–3, pp. 13–15, 24–26, 38–39
and 45–46, admit families closed under products and adjoints. Here
we derive such a family for constructing finite-dimensional tests
in the comparison of coefficients of (3.12) motivated by §10,
pp. 144–146, Proposition 10.7.

Use a second countable locally compact topological group with the
Borel measurable structure, and a sigma-finite left-invariant measure
$dg$ finite on compact sets and invariant under inversion. Write
$\pi(f)$ for `UnitaryClass.integratedLinear` with this measure.
`integrated_product` identifies the action of
$$
  (f*h)(x)=\int f(y)h(y^{-1}x)\,dy
$$
with $\pi(f)\pi(h)$ by the convolution theorem for
`compactlySupportedIntegratedAction`. `involution` is
$f^*(x)=\overline{f(x^{-1})}$. Taking matrix coefficients and
changing variables by inversion gives
$\pi(f^*)=\pi(f)^*$ using unitarity. This adjoint formula uses
inversion invariance and does not need left invariance.

Fix a compactly supported continuous function $k$ and put
$P_\pi=\pi(k)\pi(k)^*$. `corner` is the linear operator family
$$
  C_\pi(f)=P_\pi\pi(f)P_\pi.
$$
Since $P_\pi$ is self-adjoint, $C_\pi(f)^*=C_\pi(f^*)$.
For $p=k*k^*$, the function $(f*p)*(p*h)$ gives the product
$C_\pi(f)C_\pi(h)$ simultaneously for all classes. `corner_factors`
also writes $C_\pi(f)$ as $\pi(k)\pi(b)\pi(k)^*$ with the single
middle function $b=k^{*} \ast (f \ast k)$. The construction requires neither an identity test
nor a finite-rank assumption. Membership of the resulting projected
tests in a Hecke space is a separate issue.
