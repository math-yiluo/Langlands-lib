# Level operators from compact kernels

Arthur, *A stable trace formula I*, §1, pp. 13–15, §2, pp. 24–26,
and §3, pp. 38–39, uses tests with prescribed central character and
extension by the unit outside the chosen set of places. This module
constructs families of finite-dimensional actions for separating the
ordinary coefficients of §3, pp. 45–46, (3.11)–(3.12), as motivated
by the distributional comparison in §10, pp. 144–146, Proposition 10.7.
The construction is a sufficient criterion.

## Input at a level

Fix the level $L$ and its `Measures` data $m$. A `LevelKernel`
specifies a compactly supported continuous function $k$ on the local
height subgroup. Assume the following.

* The Haar measure $m.dg$ is invariant under inversion.
* For each prescribed unitary class $\pi$ the integrated operator
  $A_\pi=\pi(k)$ has finite-dimensional range $V_\pi$.
* For each compactly supported continuous $b$, form
  $(k\ast b)\ast k^*$ with the same domain measure, where
  $k^*(x)=\overline{k(x^{-1})}$. Centrally project this function
  using $m.dz$ and the level character. Its extension with the chosen
  outside unit must be the adelic central projection of some norm-one
  Hecke test.

`test` is this local projection. `CentralLift.project_mem` gives its
continuous central test property, and the lift supplies the second
part of membership in `L.space`. `projected` computes the level action
using the compact representative and the compatible measures in $m$.
Convolution and inversion identify it with $A_\pi\pi(b)A_\pi^*$.

## The compression

Write $P_\pi=A_\pi A_\pi^*$. Take all level tests whose actions agree
simultaneously with $P_\pi\pi(f)P_\pi$ for one compactly supported
continuous $f$. They form a linear space. `represents` realizes each
such operator family by a `test` using `corner_factors`, and `same`
therefore gives a representative for each member of this space.
`corner_product` and `corner_adjoint` supply common tests for products
and adjoints. All ranges lie in $V_\pi$, giving `compression`.

`interpolate` applies `corner_interpolate` to the injective inclusion
of the prescribed unitary classes in the dual. Any finite assignment
of endomorphisms of the $V_\pi$ is realized by one member of the
compression space. In particular each restriction is surjective.
If $V_\pi$ has positive dimension, the identity there and zero at
another label give distinct kernels. `dimension_pos` derives this
positivity from $A_\pi\ne 0$. The arguments require no uniform rank
bound and do not prove existence of the initial kernels or their
adelic lifts.
