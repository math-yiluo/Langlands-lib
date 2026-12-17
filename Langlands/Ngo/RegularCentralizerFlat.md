# The regular centralizer is affine, smooth and flat

Module: `Langlands.Ngo.RegularCentralizerFlat`.

Setting: `k` a field, `G` an affine group scheme over `Spec k`, `b` an action of `G` on
its Lie algebra scheme, and `J = regularCentralizer b ε`, the pullback along a section
`ε : C ⟶ Lie.vectorScheme G` of the stabilizer group scheme of `b`.

## Statements

- `isAffineHom_regularCentralizer` (an instance): `J` is affine over `C` for every
  section `ε`.
- `smooth_regularCentralizer`: if `p` is a split pinning with good characteristic, `b`
  represents the adjoint action, `χ` is a characteristic map and `ε` a Kostant section of
  `χ`, then `J` is smooth over the invariant quotient `toralBase k p.rootDatum`.
- `flat_regularCentralizer`: under the same hypotheses `J` is flat over the invariant
  quotient.
- `flat_coordinateAlgebra_regularCentralizer`: under the same hypotheses the coordinate
  algebra `Lie.coordinateAlgebra J` is a flat module over the invariant ring
  `toralInvariants k p.rootDatum`.

Smoothness of the regular centralizer over the base of the Kostant section is part of
Ngô, *Le lemme fondamental pour les algèbres de Lie*, 2.4.

## Proof

The Lie algebra scheme is affine over `Spec k` (`Lie.vectorPoints_spec`), so the
stabilizer group scheme is affine over it (`ActionStabilizer.isAffineHom_stabilizerGroup`),
and affine morphisms are stable under the base change defining `J`.

`regularOrbit` shows that the orbit map `(g, c) ↦ Ad(g) ε(c)` is smooth
(`SmoothSectionOrbit.smooth`); since `χ` is invariant under the adjoint action
(`IsCharacteristicMap.adjoint_hom`) and `ε ≫ χ = 𝟙`, the stabilizer of the section is
smooth (`ActionStabilizer.smooth_sectionStabilizer`). Smooth morphisms are flat.

For the coordinate algebra `D`, the chosen isomorphism `Lie.coordinateIso` over the base
identifies `Spec D → Spec R` with the structure morphism of `J`, which is flat; so
`R → D` is flat (`Flat.SpecMap_iff`, `RingHom.flat_algebraMap_iff`).
