# Endomorphisms of étale cohomology fixing all pulled-back classes

The module `Langlands.Cohomology.EtaleSmoothProperInertia.FixedEndomorphism`
proves two formal facts about the Library's operator
`cohomologyPullbackWithCoefficients g R q α` (module
`Langlands.Geometry.EtaleGeometricCoefficientPullback`). This operator is
pullback along `g` in étale cohomology followed by the cohomology of a
coefficient map `α : g⁻¹ P ⟶ P'`. The module is internal and asserts no result
from the literature.

## Results

- `cohomologyPullbackWithCoefficients_eq_id_iff_of_comm` (transport of
  coefficient maps). Let `g : X ⟶ X` and coefficient maps `α : g⁻¹ P ⟶ P`,
  `α' : g⁻¹ P' ⟶ P'` with an isomorphism `ε : P ≅ P'` such that
  `g⁻¹(ε) ≫ α' = α ≫ ε`. Then the operator of `α` on `H^q(X, P)` is the identity
  exactly when the operator of `α'` on `H^q(X, P')` is. Proof: naturality of
  `cohomologyPullback g R q` gives
  `op(α) ≫ H^q(ε) = H^q(ε) ≫ op(α')`, and `H^q(ε)` is invertible.
- `cohomologyPullbackWithCoefficients_eq_id_of_surjective`. Let `g : X ⟶ X`,
  `p : X ⟶ Y` and `u : Y ⟶ S` with `g ≫ p = p`, and put `π = p ≫ u` (so
  `g ≫ π = π`). For a sheaf `A` on `S`, suppose that the pullback
  `H^q(Y, u⁻¹ A) ⟶ H^q(X, p⁻¹ u⁻¹ A)` is surjective. Then the operator of `g` on
  `H^q(X, π⁻¹ A)` with the canonical coefficient map
  `projectionInverseImageIso R π π g` (that is
  `g⁻¹ π⁻¹ A ≅ (g ≫ π)⁻¹ A = π⁻¹ A`) is the identity.

## Proof of the second result

Let `θ : p⁻¹ u⁻¹ A ≅ π⁻¹ A` be the triangle comparison
`projectionInverseImageIso R u π p`. The composite of `op(θ)` on `p` and the
operator on `g` equals `op(θ)` on `p`. This uses the composition law
`cohomologyPullbackWithCoefficients_comp`, the transport along `g ≫ p = p`
(`cohomologyPullbackWithCoefficients_congr`) and the coherence of triangle
comparisons `projectionInverseImageIso_coherence`, all in
`Langlands.Cohomology.HarrisCMCohomology.GaloisSmoothFiniteLevel`. The map
`op(θ) : H^q(Y, u⁻¹ A) ⟶ H^q(X, π⁻¹ A)` is surjective: it is the surjective
pullback followed by the isomorphism `H^q(θ)`. An endomorphism fixing every
element of the image of a surjection is the identity.
