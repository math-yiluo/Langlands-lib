# Rational isogenies from regular period frames

Assume the full faithfulness of the complex torus functor
(`ComplexTorusFullFaithfulnessStatement`, the hypothesis `hR` of the
declarations from `frameHom` on). Then two complex abelian schemes with
rational actions of `D` and regular frames `f_X`, `f_Y` realizing the same
complex structure on the real regular module `ℝ ⊗ D` are isogenous,
compatibly with the actions.

- `frameLieMap` is the complex-linear map between the Lie spaces obtained by
  realizing through `f_Y` what `f_X` realizes; on rational periods it is the
  frame change `f_Y ∘ f_X⁻¹` (`frameLieMap_period`), and it intertwines the
  differentials of the two actions (`frameLieMap_left`).
- `frameHom` is the rational homomorphism whose differential is this Lie map,
  obtained from `hR` through `existsUnique_rationalHom_of_periods`
  (`ComplexRationalFullFaithfulness`); `frameIso` is the resulting rational
  isomorphism. It is equivariant (`frameIso_intertwines`) and carries `f_X` to
  `f_Y` (`regularFrameMap_frameIso`).
- `isRationalDualPullbackMultiple_of_similitude`: if a rational homomorphism
  `f : X → Y` pulls the rational Weil pairing of `λ_Y` back to `q` times that
  of `λ_X`, that is `e_{λ_Y}(f x, f y) = q · e_{λ_X}(x, y)`, then
  `f^∨ λ_Y f = q λ_X` in rational homomorphisms
  (`IsRationalDualPullbackMultiple q f λ_X λ_Y`).
  `isRationalDualPullbackMultiple_of_riemannForms` gives the same conclusion
  `f^∨ λ_Y f = q λ_X` when the rational period map of `f` pulls a Riemann
  form `E_Y` of `Y` back to `q` times a Riemann form `E_X` of `X`,
  `E_Y(f v, f w) = q · E_X(v, w)`, where `E_X` and `E_Y` are linked to `λ_X`
  and `λ_Y` by the finite Weil–Riemann formula for one common sign `ε`
  (hypotheses `hBX` and `hBY`).
  `isRationalDualPullbackMultiple_of_normalizedForms` gives
  `e^∨ λ_Y e = q λ_X` for an equivariant rational isomorphism `e` carrying
  the regular frame `f_X` to `f_Y` when the normalized period forms satisfy
  `N_Y(a, a') = q · N_X(a, a')`; it also requires `hBX` and `hBY` for one
  common sign `ε`.

This is the full faithfulness half of Riemann's description of complex
abelian varieties by their periods, used here in the form of the Library
statement `ComplexTorusFullFaithfulnessStatement`: rational periods with the
same complex structure determine the abelian scheme up to isogeny.
