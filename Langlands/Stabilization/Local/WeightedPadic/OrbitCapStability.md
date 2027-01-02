# Stability of the entry coefficients under the moving-height cut

This is an internal comparison for the cutoff in `OrbitCartanWindow`. The
polynomial-exponential convention follows J.-L. Waldspurger, *La formule des
traces locale tordue*, [arXiv:1205.1100v2](https://arxiv.org/abs/1205.1100v2),
§1.7 (pp. 13–14) and §§3.23–3.24 (pp. 92–93), adapted to `OrbitWindow.Expansion`.
The central refinement and the comparison between two domains on the quotient
by `fixedCenter X` are specific to this formulation.

## Data on the full Cartan region

For a matrix `D`, `FiniteHeights` requires every entry after integration over
its spectral parameter to vanish outside finitely many values of
`orbitMovingHeight`. The finite set may depend on $h,f,i,j$. A support bound
on the sum of the entries would allow cancellation and does not by itself
give this property.

For these indices and each natural level $k$, `OrbitEntrySeries.p` is a
finitely supported family $p_k$ of complex polynomials indexed by additive
characters on the full window lattice. Characters in its support have modulus
one and are trivial on the final integer coordinate. The polynomial variables
are the first $d$ coordinates, evaluated through `C.window.Y`. The denominator
$k+1$ in the Cartan parameter can thus be absorbed into the coefficients and
frequencies at each level. Write
$$ A_k(y)=\sum_{\chi\in\operatorname{supp}p_k}
    \chi(y)\,p_k(\chi)(Y(y)). $$
`OnFull m` requires the integral of `D.entry h f i j` over `C.frame.full k y.1`
minus $A_k(y)$ to tend to zero for $y=x+n(v,1)$ as $n$ tends to infinity,
for each $k$ and each translation $x$. All integrals on the right quotient
use its Borel structure and the pushforward of `m.ν` by quotient inversion.

## Comparison and output

`OrbitCapStability` is a conditional statement over characteristic-zero
nonarchimedean local fields for `X` with `AdmissibleCharacter X`, a compatible
`OrbitMeasure`, an `OrbitCartan`, any `OrbitMatrix` satisfying `FiniteHeights`,
and an `OrbitEntrySeries` satisfying `OnFull`. It asserts the existence of an
`OrbitEntryExpansion` whose underlying series is exactly the given one.

* `finiteHeights` retains the entrywise support condition.
* `stable` requires integrability on the full Cartan region and exact equality
  of the cut and full integrals at every level and parameter whenever the
  finite height set contains the moving heights of all nonzero values of this
  entry. This allows any such finite set, without a nesting requirement.
* `remainder` uses the compact window integral and the same ray limit and
  polynomial-exponential sum. Cofinality means that along a translated ray
  the cap eventually contains a finite support set for the entry. The same
  comparison therefore applies to any replacement cap with this property.

`OrbitEntryExpansion.constant` evaluates $p_k(1)$ at zero, where $1$ denotes
the trivial character. This is zero if that character is absent. Neither a
limit in $k$ nor existence of a series on the full region is asserted here.
