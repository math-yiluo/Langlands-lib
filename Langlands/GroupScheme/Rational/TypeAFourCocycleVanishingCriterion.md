# A criterion for the vanishing of cocycles of simply connected groups of type `A_4`

Module: `Langlands.GroupScheme.Rational.TypeAFourCocycleVanishingCriterion`.

The module states one proposition, `TypeAFourCocycleVanishingCriterionStatement`, and proves
it in the theorem `typeAFourCocycleVanishingCriterion`. It gives a sufficient condition on a
field `F` for `TypeAFourCocycleVanishing F` (module
`Rational/TypeE8QuinticAnisotropicTorusStatement`), the hypothesis of the formalized
Proposition 6.25 of Platonov–Rapinchuk.

## The statement

```lean
def TypeAFourCocycleVanishingCriterionStatement : Prop :=
  ∀ (F : Type u) [Field F] [Infinite F],
    (∀ (E : Type u) [Field E] [Algebra F E] [FiniteDimensional F E],
      Module.finrank F E ≠ 2) →
    (∀ (A : Type u) [Ring A] [Algebra F A] [FiniteDimensional F A]
      [Algebra.IsCentral F A] [IsSimpleRing A], Langlands.CentralSimple.reducedDegree F A = 5 →
        Function.Surjective (Langlands.CentralSimple.reducedNormUnits F A F)) →
    TypeAFourCocycleVanishing F
```

Let `F` be an infinite field such that

- `F` has no field extension of degree `2`, and
- for every central simple `F`-algebra `A` of degree `5` (`reducedDegree F A = 5`, that is,
  `dim_F A = 25`), the reduced norm on units `reducedNormUnits F A F : (F ⊗[F] A)ˣ → Fˣ`
  (module `Algebra/ReducedNorm`) is surjective.

Then every affine, locally finite-type, simply connected, absolutely almost-simple group over
`F` whose simple roots are numbered by `CartanMatrix.A 4` has trivial cocycles on every finite
Galois field cover `Spec M → Spec F`; that is, `H¹(F, H) = 1` for every such group `H`.

## Mathematical content

In the proof of Proposition 6.25 (printed p. 394), Platonov and Rapinchuk use
`H¹(E, G(α)) = 1` for the simply connected groups `G(α)` of type `A_4` over the maximal
solvable `{2,3}`-extension `E` of a totally complex number field; on printed pp. 393–394 they
note, for the `E`-simple subgroup `H` of type `A_4` found there, that since `E` has no
quadratic extensions `H` is an inner form, `H = SL_1(D)` for a division algebra `D` of
degree `5`; the same reasoning applies to every simply connected group of type `A_4` over
`E`. The criterion isolates the two
properties of the field behind this vanishing: the absence of quadratic extensions makes the
group inner, and `H¹(F, SL_1(A))` is the quotient `F^×/Nrd(A^×)`, which is trivial when the
reduced norm is surjective.

## Proof

1. **The star action is trivial.** If the action of the absolute Galois group on the Dynkin
   diagram were nontrivial, `TitsIndexData.starImagePair_of_A` (module
   `SimplyConnected/TypeARankOneOrbit`) shows that it acts through the reversal of the `A_4`
   chain, and `StarImagePair.finrank_starField` (module
   `SimplyConnected/OuterTypeAQuadraticExtension`) shows that the field of definition of the
   star action, `d.starField`, has degree `2` over `F`, contradicting the first hypothesis.
   Hence `d.HasInnerTypeA 4`.
2. **The group is a norm-one group.** `innerTypeANormOne` (module
   `SimplyConnected/InnerTypeANormOneProof`) gives a central simple algebra `A` of reduced
   degree `5` and an isomorphism `φ` of the group with `CentralSimpleUnits.normOne F A`, the
   group of units of reduced norm one.
3. **Cocycles of the norm-one group are trivial.** For a cocycle of `normOne F A` on
   `Spec M → Spec F`, `CentralSimpleUnits.exists_cocycle_primitive` (module
   `Rational/CentralSimpleNormOneCocycle`, using that `F` is infinite) gives a unit primitive
   `b` over `M` whose reduced norm is the image of some `a ∈ Fˣ`. By the second hypothesis
   `a` is the reduced norm of a unit of `A`, which corresponds to an `F`-point `r` of the unit
   group through `FiniteAlgebraUnits.affinePointsEquiv`.
   `CentralSimpleUnits.isTrivial_of_primitive_norm` then shows that the cocycle is trivial.
4. **Transport.** Triviality of the image of the cocycle under `φ.hom` gives triviality of
   the cocycle itself by `Cocycle.IsTrivial.of_map_retract` with the retraction `φ.inv`.

## Source

Platonov–Rapinchuk, *Algebraic Groups and Number Theory*, Section 6.8, printed pp. 393–394
(one-based PDF pp. 403–404): the identification of a simply connected group of type `A_4`
over the maximal solvable `{2,3}`-extension `E` with `SL_1(D)`, and the use of
`H¹(E, G(α)) = 1` in the proof of Proposition 6.25.
