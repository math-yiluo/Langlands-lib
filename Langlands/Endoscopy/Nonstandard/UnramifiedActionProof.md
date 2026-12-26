# Hyperspecial models make the Galois action unramified

This module proves `UnramifiedActionStatement` of
[UnitRealizationSteps](UnitRealizationSteps.md) as the theorem
`Langlands.Endoscopy.Nonstandard.PrescribedDiagrams.Realization.unramifiedAction`,
with the bound `N = n!`. It uses three supporting modules:
[ModelInertia](ModelInertia.md) (inertia acts trivially),
[BasedActionOrder](BasedActionOrder.md) (the order of the Galois image) and
[InvariantFrameExistence](../Weighted/InvariantFrameExistence.md) (an
invariant Euclidean frame).

## The transported Galois action

For `A : DiagramPinned F K` and `φ : SeparableClosure F ≃ₐ[F] K`,
`transportedAction A φ` is the homomorphism from `Gal(SeparableClosure F/F)`
to the automorphisms of the root datum of `A`. It is the Galois action of
the pinning composed with conjugation by `φ` (`AlgEquiv.autCongr`).
`transportedAction_apply` writes its value at `τ` as
`A.pin.galoisAction ((φ.symm.trans τ).trans φ)`, the expression in
`GaloisRealizes`.

`isOpen_ker_transportedAction`: the kernel is open. `starActionContinuity`
gives a finite-dimensional intermediate field `L` of `K / F` such that every
automorphism fixing `L` acts trivially. The image of `L` under `φ.symm` is
a finite-dimensional intermediate field of the separable closure. Its fixing
subgroup is open (`IntermediateField.fixingSubgroup_isOpen`) and lies in the
kernel.

## The joint image

For two pinnings `A` and `B`, `jointAction A B φ` is the product of the two
transported actions, and `JointImage A B φ` is its range, a subgroup of the
product of the two automorphism groups.

- Its kernel is the intersection of the two kernels, so it is open
  (`isOpen_ker_jointAction`).
- The joint image is finite (`finite_jointImage`). The Galois group is
  compact, so an open subgroup has finite index
  (`Subgroup.quotient_finite_of_isOpen`), and the image is isomorphic to the
  quotient by the kernel.
- For a Levi triple `T`, `jointCommonAction T φ` is the common action of the
  joint image given by the two projections. The compatibility
  `ActsTogether` is the field `T.galois`.
- `jointCommonAction_first_injective`: the first projection is injective on
  the joint image. If two elements have the same first component, then the
  uniqueness part of `Isogeny.out12_faithful` gives the same second
  component.
- `fullLeviPair T ρ`: the Levi pair whose two subsets are all roots. Both
  are Levi subsets by `isLevi_univ`. The roots and coroots are carried to
  each other by `TripleLeviProof.carriesLines_of_scale`, applied to the
  scalings `T.roots` and `T.coroots`, with nonzero scales because they are
  positive.
- `jointQuotient A B φ h` is the joint image as an `UnramifiedQuotient`,
  with projection `(jointAction A B φ).rangeRestrict`. Here `h` says that
  inertia lies in the kernel. `separableInertia_le_ker_jointAction` proves
  `h` from rational chambers and reductive integral models of both groups,
  by `modelInertia`.

## Orbits and parameters

- `isFixedBy_toralOrbit_of`: let `a` normalize `leviWeyl D S`. If one
  representative `Y` of an orbit satisfies
  `toralOrbit S (changePoint a s Y) = toralOrbit S Y`, then the orbit is
  fixed by `(a, s)`. For `Z = weylPoint w Y`, the point `changePoint a s Z`
  equals `weylPoint (a * w * a⁻¹) (changePoint a s Y)`. Since `a * w * a⁻¹`
  belongs to `leviWeyl D S`, the two changed points have the same orbit.
- `pointTransport_weylPoint` and `pointTransport_changePoint`: moving values
  from `K` to the separable closure along `φ.symm` commutes with the Weyl
  action. It turns the change of values by `(φ.symm.trans τ).trans φ` into
  the change of values by `galoisValues τ`.
- `exists_regularParameter`: let `X` be a regular toral point over `K` with
  nonempty stable class. Then `toralOrbit Set.univ (pointTransport φ X)` is
  a regular parameter of the joint quotient. It is regular because `φ.symm`
  is injective. For the Galois condition at `τ`,
  `stableToralClassRational` gives `IsFixedToralClass A.pin X`, which is
  stated with the star action. Since the chamber of `A` is rational
  (`T.chamber₁`), the star action equals the Galois action. Moving the
  resulting orbit equality along `φ.symm` and applying
  `isFixedBy_toralOrbit_of` gives the fixed-point condition. Here the
  normalization hypothesis is `leviWeyl_conj`.

## The theorem `unramifiedAction`

Given `n`, take `N = n!`. Assume a triple `T` with ranks at most `n`,
residue characteristic `p > n!`, and reductive integral models `M₁` and
`M₂`. Take for `φ` the isomorphism `IsAlgClosure.equiv` between the
separable closure, which is algebraically closed in characteristic zero, and
`K`. Then take:

- `Γ` the joint image, `ρ = jointCommonAction`, `M = fullLeviPair`, and
  `π = jointQuotient`, with the inertia condition from
  `separableInertia_le_ker_jointAction`;
- `V = FrameSpace ρ.first` and `e = frameEquiv ρ.first`, so that
  `InvariantFrame` is `invariantFrame_frameEquiv`;
- `j` the bijection of regular parameters given by
  `mapsRegularParameters_unique`, for the toral units
  `DiagramCartanProof.toralUnits` over the separable closure.

The conclusions follow.

- Both Levi subsets are `Set.univ` by definition.
- `p` does not divide the order of `Γ`, by `not_dvd_card_of_based` for the
  first projection. The coroots of `A` span its cocharacters because `A` is
  simply connected (`GaloisPinningData.corootSpan_eq_top_of_simplyConnected`
  with `T.sc₁`). The first projection is injective, and it preserves the
  simple roots by the first clause of `ActsTogether`.
- `GaloisRealizes` for `A` and `B` is `transportedAction_apply`.
- `MapsRegularParameters` holds for every proof of `ToralUnits`, since it
  is a proposition.
- Parameters exist by `exists_regularParameter`.
- For the last clause, `T.toLeviTriple.lieMap` is toral transport over
  `K`. `toralTransport_postcomp` moves it across `φ.symm`, and then
  `MapsRegularParameters` for `j` gives the orbit of the image.
