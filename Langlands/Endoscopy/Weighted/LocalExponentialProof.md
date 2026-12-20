# The exponential bijection over a nonarchimedean local field

`Langlands.Endoscopy.Weighted.localExponential` proves `LocalExponentialStatement` of `Langlands.Endoscopy.Weighted.LocalExponential`. It concerns the graph given by the exponential series in **every** algebraic matrix representation over the ground field. The hypotheses and the origin of the numerical bound are described in the statement module. The argument here derives the graph directly from matrix analysis, character lattices and the coordinate algebra of the group.

## The strict radius

Write $K$ for the local field, $p$ for its residue characteristic and $R=\|p\|^{1/(p-1)}$. Equip $K$ with the norm compatible with its valuation topology and its algebraic closure with the spectral norm. `LocalRadius` supplies $0<R<1$ and the valuation estimate with $e=\operatorname{ord}_K(p)$.

The lemma `bounds_on_torus` applies to a rational maximal torus and any representation of it. Choose a finite Galois splitting field and embed it into the algebraic closure. The group bound tests the resulting split subtorus, so $me+1<p$ holds for every positive $m$ with totient at most the rank of the character lattice. The proof uses this part of the bound and does not need the additional dimension inequality. `TorusEstimate` then upgrades the bounds $\|z\|<1$ for a tangent eigenvalue and $\|z-1\|<1$ for a point eigenvalue to strict bounds by $R$. Its key ingredient is the estimate for an inertia invariant product over a short lattice orbit proved in `LatticePeriod`, `InertiaEstimate` and `InertiaField`.

## From tori to the group

On the Lie side, convergence of the matrix powers to zero implies $\|z\|<1$ by `EigenvalueLimit`. The semisimple part of the Lie element lies in the tangent image of a rational maximal torus. `LieSpectrum` shows that its matrix in the representation retains the given characteristic root. Apply `bounds_on_torus` to the restricted representation.

On the group side, a rational point of a maximal torus whose $p^m$-th powers tend to the identity has $\|z-1\|<1$ in each representation, by `EigenvalueLimit` and the residue field calculation. Again `bounds_on_torus` gives the strict estimate. The ball $\{z:\|z-1\|<R\}$ is closed in the ultrametric topology. `ToralDensity.of_tori` from `Exponential.ToralSpectrum` thus extends this spectral condition to all topologically unipotent points, using continuity of the matrix entries. Translating roots by one gives the desired estimate for the point matrix minus the identity.

## Recovering the graph

`factorial_bound` in `SmallBall` gives $R^{n-1}\leq\|n!\|$ for positive $n$, together with the degree zero case in the natural number indexing. Apply `of_spectral_bounds` from `GraphReduction` with this estimate and the two spectral bounds. Its matrix argument uses triangularization and contraction in a small ball. Its coordinate algebra argument assembles the representation series into a unique rational point and the limits of scaled power differences into a unique topologically nilpotent tangent vector. This proves both directions, including topological unipotence of the forward image, with the rational point topology of the statement.
