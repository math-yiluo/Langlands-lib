# The specialization unit of the strict target trait

Notation is that of [the strict target trait](StrictTargetTrait.md). For a ring `R` with maps
`a : R ⟶ Ω` and `b : R ⟶ κ`, the model `NearbyCyclesModel.ofTrait a b` of weil-conjectures is
`Spec R` as a model of `Spec Ω` with special fibre `Spec κ`, inclusions `j = Spec a`,
`i = Spec b` and `ε = 𝟙`. Its nearby cycles are `Li^* Rj_*`, and its specialization unit
`(ofTrait a b).unit Λ : Λ ⟶ Li^* Rj_* Λ` is built from the unit of `Lj^* ⊣ Rj_*` at the
tensor unit and the unit isomorphisms `leftDerivedUpperStarUnitIso` of the pullbacks.

The module `Langlands.Correspondence.Laumon.StrictTargetTraitUnit` proves that, with finite
coefficients `Λ = Profinite.continuousMapRingObj T` (`T` a finite discrete ring), the
specialization unit of the model `ofTrait a b` of a strictly henselian local ring `R` with
separably closed generic field and a separably closed field contained in `R` is invertible. In
particular the specialization unit of the strict target trait `strictTargetTrait k` is
invertible for every field `k`. This is the case of the trait itself in SGA 7 XIII, (2.1.2.3) and Proposition
(2.1.4), pp. 99–100: the nearby cycles are `ī^* Rj̄_*`, and their stalk at the closed point is the
cohomology of the geometric generic point, which for a separably closed field and the constant
sheaf is the constant sheaf in degree `0`. No hypothesis on the characteristic of `k` or of `T`
is needed. The proof below does not compute this cohomology. It compares the model of `R` with
the model `Spec κ₀` of a separably closed field `κ₀` contained in it, whose generic and special
points are both `Spec κ₀`, by the exchange theorem
`NearbyCyclesModel.isIso_pullbackExchange_ofTraitHom_app` of weil-conjectures.

## Derived pullback along an isomorphism

Here `Λ` is an arbitrary commutative condensed ring.

- `leftDerivedUpperStarEquivalenceOfIsIso`: for an isomorphism of schemes `g : X ⟶ Y`, the
  derived pullback `Lg^*` is an equivalence of derived categories with inverse `L(g⁻¹)^*`. The
  unit and counit isomorphisms are composed of `leftDerivedUpperStarId` and
  `leftDerivedUpperStarCompOfEq` for `g⁻¹ ≫ g = 𝟙` and `g ≫ g⁻¹ = 𝟙`.
- `isIso_derivedUpperStarLowerStarAdjunction_unit_of_isIso`: for such `g` the unit of
  `derivedUpperStarLowerStarAdjunction Λ g` (that is, of `Lg^* ⊣ Rg_*`) is invertible. The left
  adjoint is an equivalence, hence fully faithful, and the unit of an adjunction with fully
  faithful left adjoint is invertible (Mathlib's `Adjunction.unit_isIso_of_L_fully_faithful`).
- `isIso_unit_ofTrait_id`: for every commutative ring `κ`, the specialization unit of
  `ofTrait (RingHom.id κ) (RingHom.id κ)` is invertible. Its inclusions `j` and `i` are
  `Spec` of the identity, which is an isomorphism. Unfolding `NearbyCyclesModel.unit`, it is
  the inverse of a unit isomorphism followed by `Li^*` of the unit of `Lj^* ⊣ Rj_*` at the
  tensor unit composed with `Rj_*` of an isomorphism; the unit of the adjunction is invertible
  by the previous lemma, and functors preserve isomorphisms.

## Strictly henselian local rings

From here on `Λ = Profinite.continuousMapRingObj T` for a finite discrete ring `T`.

- **`isIso_unit_ofTrait_of_isSepClosed`**: let `R` be a strictly henselian local ring, `Ω` and
  `κ₀` separably closed fields, `κ` a field, `a : R ⟶ Ω`, `b : R ⟶ κ` with kernel the maximal
  ideal of `R`, and `e : κ₀ ⟶ R` any ring map. Then the specialization unit of `ofTrait a b` is
  invertible.

  Proof. The field `κ₀` is a strictly henselian local ring
  (`IsStrictlyHenselianLocalRing.of_isSepClosed`), and `e`, a ring map out of a field, is a
  local homomorphism. So `e`, with `c = a ∘ e` and `d = b ∘ e`, gives a morphism of models from
  `ofTrait a b` to the model `ofTrait (RingHom.id κ₀) (RingHom.id κ₀)` of the field `κ₀`, whose
  generic and special points are both `Spec κ₀` (`NearbyCyclesModel.ofTraitHom`). The
  weil-conjectures theorem `NearbyCyclesModel.isIso_pullbackExchange_ofTraitHom_app` says that
  the pullback exchange of such a morphism is invertible at every complex on the generic point
  of the target bounded below of étale origin, with coefficients in any finite discrete ring `T`.
  Its hypotheses are a local homomorphism of strictly henselian local rings, separably closed
  generic fields, and a special map of the source ring with kernel its maximal ideal; here the
  target ring is the field `κ₀`. The tensor unit is such a complex: weil-conjectures'
  `plusEtaleOrigin_leftDerivedUpperStar_obj_unit` gives it for the pullback of the unit along
  `𝟙 (Spec κ₀)`, which is isomorphic to the unit
  (`leftDerivedUpperStarUnitIso`), and the property passes along the isomorphism
  (`ObjectProperty.prop_of_iso`). The specialization unit of the target model is invertible by
  `isIso_unit_ofTrait_id`, and weil-conjectures'
  `NearbyCyclesModel.Hom.isIso_unit_of_isIso_pullbackExchange_app` (the unit law of the pullback
  exchange) transfers invertibility to the specialization unit of `ofTrait a b`.

  The weil-conjectures documentation relates the exchange theorem to SGA 4½, *Th. finitude*,
  Proposition 3.7, p. 247 (compatibility of vanishing cycles with change of trait), for `X = S`.
  It is a formal analogue of that case of wider scope. The printed proposition is about a
  (surjective) morphism of strictly local traits and sheaves of torsion prime to the residue
  characteristic. The formal theorem also allows the base model of a field, as used here, and
  arbitrary finite discrete coefficients. This wider scope is what makes the result of this
  module hold without any hypothesis on the characteristic of `T`.

- **`isIso_unit_strictTargetTrait`**: for every field `k`, the specialization unit of
  `strictTargetTrait k = ofTrait (strictGenericHom k) (strictResidue k)` is invertible. This is
  the previous theorem with `R = R^nr = endStrictRing k`, strictly henselian by the instance
  `isStrictlyHenselianLocalRing_endStrictRing'` of
  [the strict end ring is strictly henselian](StrictTargetTraitStrictlyHenselian.md);
  `Ω = Ω_s = endGenericClosure k`, a separable closure of `endField k`; `κ = strictResidueRing k`
  with the field structure of the quotient by the maximal ideal `strictMaximalIdeal k`;
  `κ₀ = endConstants k`, separably closed by `isSepClosed_endConstants`; and
  `e = strictConstantsHom k`. The kernel of `strictResidue k`, the quotient map, is
  `strictMaximalIdeal k`, which is the maximal ideal of `R^nr` (`maximalIdeal_endStrictRing`).

## Points of the Lean proof

- In `isIso_unit_ofTrait_of_isSepClosed` the morphism of models is not written out: the lemma
  `NearbyCyclesModel.Hom.isIso_unit_of_isIso_pullbackExchange_app` is applied with all its
  implicit arguments left to unification, so that the morphism of models is the one in the type
  of the exchange hypothesis. The instance argument for the target model is the invertibility
  given by `isIso_unit_ofTrait_id`, passed through the tactic `exact_mod_proofs`, which matches
  the two up to proofs nested in them.
- The module removes the instances `CategoryTheory.sfbRegularAbMonoidal` and
  `CategoryTheory.sfbRegularAbSymmetric` and the four instances
  `AlgebraicGeometry.ProEtale.ModuleRingedComparison.compactInternalHasDerivedCategory`,
  `compactInternalDerivedCategory`, `compactInternalDerivedMonoidal` and
  `compactInternalDerivedMonoidalStruct`, and makes `HasDerivedCategory.ofIsGrothendieckAbelian`
  a local instance, so that the derived categories and their tensor units elaborate with the
  same instances as in the weil-conjectures lemmas the proofs apply.

## Axioms

Every declaration of the module is used in the proof of
`Langlands.Henniart.Laumon.strictIdentityTraitCycles`
(module `Langlands.Correspondence.Laumon.StrictIdentityTraitCycles`), for which
`#print axioms` lists only `propext`, `Classical.choice` and `Quot.sound`.

## Imports

The module imports `Langlands.Correspondence.Laumon.StrictTargetTraitStrictlyHenselian` and, from
weil-conjectures, `WeilConjectures.SixFunctors.Etale.BaseChangeTheorems.StrictlyHenselianSections`,
`WeilConjectures.TraceFormula.Specialization.NearbySmoothUnit` (the unit law of the pullback
exchange), `WeilConjectures.TraceFormula.Specialization.ResidueConstantThickOrigin` (étale origin
of the unit) and `WeilConjectures.Tactic.ExactModProofs`.
