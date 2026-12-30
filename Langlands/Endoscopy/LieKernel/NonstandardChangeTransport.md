# Transport of stable toral classes by a change of Fourier pairing

The module `Langlands.Endoscopy.LieKernel.NonstandardChangeTransport` shows that a
change of Fourier pairing $\tau$ moves stable toral classes to stable toral classes. Here
$\tau$ is a linear map of the rational Lie algebra commuting with the rational adjoint
action, as produced by `KernelChangeStatement`.

## The coefficient extension

- `extend K τ` is the $K$-linear extension of $\tau$ to $\operatorname{Lie}(G)(K)$. In the
  natural finite coordinates `Lie.finiteCoordinates` it is the matrix of $\tau$ with
  entries mapped to $K$ (`extend_coords`). It agrees with $\tau$ on extended rational
  vectors (`extend_ext`).
- `extend_adjoint`: for a connected reductive group over a nonarchimedean local field,
  `extend K τ` commutes with the adjoint action of every $K$-point. By
  `ChangeAdjoint.affineMatrix_comm`, which rests on density of the rational points, the
  coordinate adjoint matrix of each point commutes with the matrix of $\tau$ on rational
  vectors. Evaluating on the standard basis gives equality of the matrices.

## Stable classes

- `mem_class_iff`: $Y\in$ `stableToralClass D.pin X` if and only if
  `AtTorus D g Y X` for some geometric point $g$.
- `class_transport`: let $x_0\in C(X)$ with `AtTorus D g₀ x₀ X`, and let $X''$ satisfy
  `AtTorus D g₀ (τ x₀) X''`. Then $\tau$ maps $C(X)$ into $C(X'')$. Write
  $\tau_K$ for `extend K τ`. If $\operatorname{Ad}(g)x_K=\operatorname{vec}X$, then
  $$
  \operatorname{Ad}(g)(\tau x)_K=\tau_K\operatorname{vec}X
  =\operatorname{Ad}(g_0)\tau_K(x_{0})_K=\operatorname{vec}X''.
  $$

The transport of stable classes under the change of pairing is used implicitly in
J.-L. Waldspurger, *Le lemme fondamental implique le transfert* (1997), §3.2, p. 163,
where $\widehat i(X,\cdot)$ is replaced by $\widehat i(\tau X,\cdot)$.
