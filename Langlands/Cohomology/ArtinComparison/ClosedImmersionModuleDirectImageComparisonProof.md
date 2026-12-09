# Proof of the closed-immersion direct-image comparison

`closedImmersionModuleDirectImageComparison` proves
`ClosedImmersionModuleDirectImageComparisonStatement`. Let `i : X ⟶ P` be a morphism of
`ℂ`-schemes with `X` reduced, `P` locally of finite type over `ℂ` and `i.left` a closed
immersion, and let `F` be a coherent module on `X`. Then
`(complexModuleDirectImageComparison i).app F`, from the analytification of the algebraic
direct image `i_* F` to the direct image along `X(ℂ) ⟶ P(ℂ)` of the analytification of `F`, is
an isomorphism. This is the closed-subvariety case of J.-P. Serre, *Géométrie algébrique et
géométrie analytique*, n° 10, Proposition 11, and the closed-immersion case of SGA 1,
Exposé XII, Théorème 4.2, in degree zero.

## Proof

The theorem composes two results.

- `closedImmersionVanishingGerms` (module `ClosedImmersionVanishingGermsProof`) proves
  `ClosedImmersionVanishingGermsStatement`: near a complex point of `P`, a holomorphic function
  that vanishes on the complex points of `X` is a finite sum of holomorphic multiples of regular
  functions on one Zariski open whose restrictions to `X` are zero. This is the analytic
  Nullstellensatz of Serre, n° 6, Proposition 4, in the scalar-germ model of the Library.
- `closedImmersionModuleDirectImageComparison_of_vanishingGerms` (module
  `ClosedImmersionModuleDirectImageReduction`) derives
  `ClosedImmersionModuleDirectImageComparisonStatement` from
  `ClosedImmersionVanishingGermsStatement`. It treats the comparison as a mate of the
  analytification square (`isIso_complexModuleDirectImageComparison_app`) and checks two
  invertible maps: the counit `i^* i_* F ⟶ F` along the scheme morphism `i`, and the unit of
  inverse and direct image along the map of complex points, evaluated at `(i_* F)ᵃⁿ`. Both come
  from the essential-image criterion for direct images along closed quotient morphisms of
  ringed spaces (Stacks, Tag 08KS). The vanishing-germs statement is used to show that the
  holomorphic functions vanishing on `X(ℂ)` annihilate `(i_* F)ᵃⁿ`. That reduction uses no
  coherence hypothesis on `F`.

The proof term is
`closedImmersionModuleDirectImageComparison_of_vanishingGerms closedImmersionVanishingGerms`.

J.-P. Serre, *Géométrie algébrique et géométrie analytique*, Ann. Inst. Fourier 6 (1956),
1–42. Literature ID `serre-1956-gaga`.
