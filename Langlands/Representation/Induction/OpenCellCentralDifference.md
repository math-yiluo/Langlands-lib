# An open-cell functional detecting non-scalar actions on Jacquet modules

The module `Langlands.Representation.Induction.OpenCellCentralDifference`
(namespace `Langlands.Induction.OpenCell`) gives a criterion for showing that an
element \(z\in P\) acts non-semisimply on the Jacquet module of a smoothly induced
representation, by integrating along an open cell. Here \(z\) acts on \(W\) by a scalar
and conjugates the cell parameter by a nonzero dilation. In the rank-one application,
\(z\) is central in the covered torus, not in \(P\).

## Setting

\(G\) is a topological group, \(P\le G\) a subgroup and \(\psi\) a complex
representation of \(P\) on \(W\). The smooth induced representation
`smoothInduced P ψ` acts by right translation on `SmoothFunctions P ψ`; `eval`
evaluates such a function, and `Langlands.LevelZero.eval_cov` records the covariance
\(f(px)=\psi(p)f(x)\). Let \(F\) be a field with a Hausdorff topology and a
measure \(\mu\) that is finite on compact sets and invariant under additive
translation. Let \(u:F\to G\) be a continuous homomorphism (written on
`Multiplicative F`) with image in \(P\), and let \(w\in G\). The *cell* is
\(x\mapsto w\,u(x)\).

## The functional

- `vanishing P ψ` is the subrepresentation of \(P\) formed by the induced
  functions vanishing on \(P\).
- `cellValue ℓ f x` is \(\ell(f(w\,u(x)))\) for a linear form \(\ell\) on \(W\).
  `continuous_cellValue` shows it is continuous: \(f\) is locally constant.
- `hasCompactSupport_cellValue`: assume that for every open subgroup \(K\) of
  \(G\), the cell lies in \(PK\) outside a compact subset of \(F\). Then for \(f\)
  vanishing on \(P\), the cell values have compact support. The function \(f\)
  is right invariant under some open \(K\), so it vanishes on \(PK\).
- `cellIntegral` is \(\int_F \ell(f(w\,u(x)))\,d\mu(x)\).
  `vanishingFunctional` is this integral as a linear form on the vanishing
  functions. `vanishingFunctional_invariant` proves its invariance under
  \(u(F)\), by translation invariance of \(\mu\).
- `not_mem_ker_of_cellIntegral_ne_zero` assumes that every finite subset of
  \(u(F)\) lies in a compact open subgroup. A vanishing function with nonzero
  cell integral is then not in the kernel of the \(u(F)\)-coinvariants of the
  whole induced representation. The functional factors through the coinvariants
  of the vanishing functions (`Representation.Coinvariants.lift`). Those
  coinvariants inject into the coinvariants of the induced representation by
  `coinvariants_map_injective_of_smooth`.

## The central difference

Let \(z\in P\) act on \(W\) by a scalar \(c\), and let \(a,b\in\mathbb C\) with
\(ac=b\). The name refers to the use for \(z\) central in a Levi subgroup;
only the scalar action and the conjugation identities below are assumed.

- `centralDifference_vanishing`: \(a\cdot(z\cdot f)-b\cdot f\) vanishes on \(P\),
  since \(f(pz)=\psi(p)\psi(z)f(1)\).
- `eval_cell_smoothInduced`: let \(\lambda\in F\) and suppose \(u(x)z=z\,u(x\lambda^{-1})\) and
  \(wz=z'w\) with \(z'\in P\) acting by a scalar \(c'\). Then
  \((z\cdot f)(w\,u(x))=c'\,f(w\,u(x\lambda^{-1}))\).
- `cellIntegral_centralDifference`: assume \(\lambda\ne0\),
  \(\int\varphi(x\lambda^{-1})\,d\mu=m\int\varphi\,d\mu\) for all \(\varphi\),
  and \(ac'm=b\). Let \(B\) be a compact set containing the support of the cell
  values of the central difference, and suppose
  \(B'=\{y: y\lambda\in B\}\) is compact as well. Then
  \[
  \int_F \ell\bigl((a\,z\cdot f-b\,f)(w\,u(x))\bigr)\,d\mu
   = b\int_F(\mathbf 1_{B'}-\mathbf 1_B)(y)\,\ell(f(w\,u(y)))\,d\mu(y).
  \]
  Inside \(B\) the integrand is \(ac'\Phi(x\lambda^{-1})-b\Phi(x)\) with
  \(\Phi(x)=\ell(f(w\,u(x)))\). The rescaling identity moves the first term to
  \(B'\). Neither term need be integrable on \(F\); their difference is.
- `trace_eq_sum_coord`: the trace of an endomorphism is
  \(\sum_i e_i^*(\varphi(e_i))\) for a basis \((e_i)\).
- `exists_centralDifference_not_mem_ker` (the criterion): let \(W\) be
  finite-dimensional, let \(\lambda\ne0\), \(ac=b\), \(ac'm=b\) and \(b\ne0\). Suppose there are a set \(C_0\) and \(\beta(x)\in P\) (`bOf x` in Lean) such
  that every vector \(v\) has a test function \(f\) with
  \(f(w\,u(x))=\psi(\beta(x))v\) for \(x\notin C_0\). Suppose also that every compact
  set lies in a compact \(B\) of the kind above, with
  \(\mathbf 1_{B'}-\mathbf 1_B\) supported outside \(C_0\) and
  \[
   \int_F(\mathbf 1_{B'}-\mathbf 1_B)(y)\,\operatorname{tr}\psi(\beta(y))\,d\mu(y)\ne0 .
  \]
  Then for some test function \(f\), the central difference
  \(a\cdot(z\cdot f)-b\cdot f\) is not in the kernel of the
  \(u(F)\)-coinvariants. Summing the previous formula over a basis gives \(b\)
  times the displayed trace integral. So one of the cell integrals is nonzero.

## Use

In the Jacquet module the class of \(a\cdot(z\cdot f)-b\cdot f\) is
\((a\pi(z)-b)\) applied to the class of \(f\). With \(a\) the normalizing
modulus and \(b\) the central character value, the criterion shows that \(z\)
does not act by a scalar on the Jacquet module. For a principal series of a
covering group of rank one, the cell is the big Bruhat cell \(w\,u(x)\). Its
factorization \(w\,u(x)=\beta(x)\,\bar u(1/x)\) gives the asymptotic values of a test
function supported near \(P\). The trace integral is then a sum over an annulus
of the character of the torus representation.

## Provenance

This is an internal construction. Its statements concern abstract data, and the
regularized cell integral is computed exactly. It underlies the non-semisimplicity
of the Jacquet module of a principal series at a trivial root character.

Evaluation respects addition, scalar multiplication and left covariance. [Evaluation on smooth induced functions](../LevelZero/Indicator.md)
