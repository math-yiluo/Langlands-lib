# An archimedean zeta test with positive real pairing

In the proof of Corollary 13.8 of Godement and Jacquet, *Zeta Functions
of Simple Algebras*, LNM 260 (1972), printed pp. 180–181, the global
zeta integral is evaluated on factorizable tests. To show that such an
integral is nonzero for a suitable choice, this module chooses
archimedean Schwartz tests concentrated near the identity, where a given
archimedean coefficient has positive real part. Here `A` is a
finite-dimensional algebra over the number field `F`, `d = dim_F A`,
`G = FiniteAlgebraUnits.groupScheme (Module.finBasis F A)`, and `G∞` is
the group of archimedean adelic points of `G`.

## Definitions

- `infiniteBasisCoordinates F A v x`: for an infinite place `v` and a
  point `x ∈ G(F_v)`, the coordinates in `F_v^d` of the corresponding
  unit of `F_v ⊗_F A` in the base change of `Module.finBasis F A`.
- `realInfiniteBasisCoordinates` and `complexInfiniteBasisCoordinates`:
  the same coordinates in `ℝ^d` at real places and in `ℂ^d` at complex
  places, through the identifications of the completions with `ℝ` and
  `ℂ`.
- `infiniteZetaTestProduct F A ΦR ΦC a`: for Schwartz functions `ΦR v` on
  `ℝ^d` at the real places and `ΦC v` on `ℂ^d` at the complex places,
  the product over all infinite places of these functions evaluated at
  the coordinates of the components of `a ∈ G∞`.

## Results

- `continuous_infiniteZetaTestProduct`: `infiniteZetaTestProduct F A ΦR ΦC`
  is continuous on `G∞`.
- `exists_infiniteZetaTestProduct`: let `α : G∞ → ℂ` be continuous with
  `α 1 = 1`. Then there are Schwartz tests `ΦR`, `ΦC` whose product
  `β = infiniteZetaTestProduct F A ΦR ΦC` satisfies `β 1 = 1`, takes only
  nonnegative real values, and vanishes wherever the real part of `α` is
  not positive: `β a ≠ 0` implies `0 < Re α(a)`.
- `infiniteZetaTestProduct_eq_row`: when `A` is central simple, for an
  adelic point `a`, the product at the archimedean component of `a` equals
  the product of the archimedean factors `ΦR v` and `ΦC v` of the global
  scalar row coordinates `rowCoordinates F A` of the adelic unit
  corresponding to `a`. So it agrees with the archimedean part of the
  global restricted tensor test.

## Proof

At each infinite place, the affine point chart, the open inclusion of
the units in `F_v ⊗_F A` and the basis coordinates give an open embedding
of `G(F_v)` into `ℝ^d` or `ℂ^d`. The set where `Re α > 0` is an open
neighborhood of the identity in `G∞`, which is homeomorphic to the
product of the groups `G(F_v)`. It therefore contains a product of open
neighborhoods of the identities. In each chart a smooth bump function
`ContDiffBump`, equal to one at the image of the identity and supported
in the image of the chosen neighborhood, gives a compactly supported
Schwartz function with nonnegative real values. If the product test is
nonzero at `a`, every factor is nonzero, so every component of `a` lies
in its neighborhood and `Re α(a) > 0`. The last result compares the local
coordinates with the archimedean projections of the global row
coordinates (`adeleProjection_rowCoordinates`).
