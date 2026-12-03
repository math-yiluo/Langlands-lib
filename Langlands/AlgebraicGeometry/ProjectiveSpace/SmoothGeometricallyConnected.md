# Polynomial projective space is smooth and geometrically connected

Lean module: `Langlands.AlgebraicGeometry.ProjectiveSpace.SmoothGeometricallyConnected`,
namespace `Langlands.AlgebraicGeometry.ProjectiveSpace`. It contains no `sorry` and no new
axioms.

`ProjectiveSpace R n` is the Library's `Proj` of the polynomial ring `R[X₀, …, Xₙ]` with its
grading by total degree (`projectiveSpaceGrading R n`), and
`projectiveSpaceToSpec R n : ProjectiveSpace R n ⟶ Spec R` is its structure morphism. `Away 𝒜
(X j)` is the degree-zero localization away from `X j`, the ring of the standard chart
`D₊(X j)`.

## Declarations

- `natCard_ne n j`: the complement of one index in `Fin (n + 1)` has `n` elements.
- Instance `isStandardSmoothOfRelativeDimension_away R n j`: each chart algebra
  `Away 𝒜 (X j)` is standard smooth of relative dimension `n` over `R`. It is isomorphic to the
  polynomial algebra over `R` in the `n` variables indexed by `{k // k ≠ j}` (`chartEquiv` of
  `Langlands.AlgebraicGeometry.ProjectiveSpace.FlatStructure`), and a polynomial algebra in `n`
  variables is standard smooth of relative dimension `n` (Mathlib's
  `Algebra.IsStandardSmoothOfRelativeDimension.mvPolynomial`).
- Instance `smoothOfRelativeDimension_projectiveSpaceToSpec R n`: `projectiveSpaceToSpec R n`
  is smooth of relative dimension `n`. The property is local on the source, so it is checked
  on the standard affine charts. There the morphism is `Spec` of the algebra map of the chart
  algebra (`ProjSpace.awayι_comp_π`), which is smooth of relative dimension `n` by the
  previous instance.
- `genericPoint R n`, for a domain `R`: the zero ideal of `R[X₀, …, Xₙ]` as a point of
  `ProjectiveSpace R n`. It is prime because `R[X₀, …, Xₙ]` is a domain, and it does not
  contain the irrelevant ideal because `X₀` is a nonzero element of degree one.
- Instance `irreducibleSpace_projectiveSpace R n`, for a domain `R`: `ProjectiveSpace R n` is
  irreducible. Every homogeneous prime contains the zero ideal, so every point lies in the
  closure of `genericPoint R n` (`ProjectiveSpectrum.le_iff_mem_closure`); the whole space is
  the closure of a point, hence irreducible.
- Instance `connectedSpace_projectiveSpace R n`, for a domain `R`: `ProjectiveSpace R n` is
  connected, as an irreducible space.
- Instance `geometricallyConnected_projectiveSpaceToSpec k n`, for a field `k`:
  `projectiveSpaceToSpec k n` is geometrically connected. Over a field it suffices that every
  base change along `Spec K ⟶ Spec k`, for a field extension `K` of `k`, is connected
  (Mathlib's `geometrically_iff_of_commRing`). Such a base change is isomorphic to
  `ProjectiveSpace K n` (`baseChangeMap_isPullback` of
  `Langlands.AlgebraicGeometry.ProjectiveSpace.BaseChange`), which is connected by the
  previous instance.

## Mathematical background

Projective `n`-space over a ring `R` is covered by `n + 1` affine charts, each isomorphic to
affine `n`-space over `R`; hence it is smooth of relative dimension `n` over `R`. Over a domain
it is irreducible with generic point the zero ideal, and its formation commutes with base
change, so over a field it is geometrically irreducible and in particular geometrically
connected. These are standard facts; the module proves them directly from the chart
description of the Library's `ProjectiveSpace`.
