# Torsion points of a Néron model over a strictly Henselian trait and its special fibre

Let `N : NeronModel W L A` be a Néron model over a discrete valuation ring `W`. Let `k̄` be
the algebraic closure of the residue field and `N.geometricSpecialFibre` the base change of
`N.group` along the geometric special point `Spec k̄ ⟶ Spec W`. The module
`Langlands.AbelianScheme.NeronModelSpecialPoints` shows the following when `W` is strictly
Henselian and `ℓ` is invertible in `W`: reduction from `N(W)` to `N_k̄(k̄)` is bijective on
`ℓ^n`-torsion for every `n`.

## Contents

- `isUnit_natCast_globalSections`: a natural number invertible in `R` is invertible in
  `Γ(Spec R, ⊤)`.
- `specialBase W`: the geometric special point as a morphism to the terminal object over
  `Spec W`.
- `specialPointsHom N : (Over.mk (𝟙 (Spec W)) ⟶ N.group.X) →*
  (Over.mk (𝟙 (Spec k̄)) ⟶ N.geometricSpecialFibre.toGrp.X)` is reduction. It precomposes
  with `specialBase`, then applies `baseChangePointsEquiv` along the geometric special point.
- `specialPointsHom_eq_one_of_torsion` (no Henselian hypothesis): if `m` is invertible in
  `W`, `x ^ m = 1`, and `x` reduces to `1`, then `x = 1`.
- `exists_specialPointsHom_eq_of_torsion` assumes `W` Henselian with separably closed
  residue field and `m` invertible in `W`. Then every `y` with `y ^ m = 1` is the reduction
  of some `x` with `x ^ m = 1`.
- `specialPointsHom_level_bijective`: for `ℓ` invertible in `W` and every `n`,
  `GroupScheme.Tate.pointLevelMap N.specialPointsHom (ℓ ^ n)` is bijective.

## Proof

Smoothness of `N.group` (`N.property.smooth`) and `torsion_etale_of_smooth` make the
`m`-torsion scheme `torsion N.group m` étale over `Spec W`. Points of order dividing `m`
are exactly the points that factor through this torsion scheme
(`exists_torsion_lift_iff_pow`).

- Injectivity. Lift `x` and `1` to sections of the torsion scheme. These lifts agree at
  the geometric special point, because the torsion inclusion is a monomorphism. Hence they
  are equal by `eq_of_geometricSpecialPoint_comp_eq`.
- Surjectivity. A torsion point `y` corresponds, through `baseChangePointsEquiv`, to a
  geometric point of the torsion scheme over the geometric special point.
  `exists_section_of_geometricSpecialPoint` extends it to a section over `Spec W`. Its
  composite with the torsion inclusion is the required `x`.

`GroupScheme.Tate.pointLevelMap_bijective` combines the two statements for `m = ℓ ^ n`.

## Provenance

This is a pointwise form of the comparison of the torsion of the Néron model with the
torsion of its special fibre in SGA 7 I, Exposé IX, 2.2.1–2.2.4 and in the proof of
Proposition 2.2.5. The source passes through the finite part of the quasi-finite separated
torsion scheme over the Henselian trait ((2.2.3.1), (2.2.3.3)) and the equivalence between
finite étale schemes over the trait and over its residue field (2.2.4). This module works
on points and does not form the finite part: sections of the étale torsion scheme are read
off at the geometric special point by the lemmas of
`Langlands.AlgebraicGeometry.StrictHenselianEtaleSections`. Source: transcription
`grothendieck-1972-sga7-i-expose-ix-sections-2-4-transcription`, 2.2.1–2.2.5.
