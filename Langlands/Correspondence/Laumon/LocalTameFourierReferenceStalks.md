# Ranks and wild actions of the local Fourier reference stalks

The reference objects in Laumon (1987), Proposition (2.5.3.1), printed
pp. 165–167, are the constant line, the Tate twist \(E(-1)\), and a
Kummer line multiplied by a Gauss line from the constants. On the end
traits at \(\infty'\) and \(0'\) their local Fourier transforms are again
tame lines. This file shows the corresponding fact for the reference
complexes themselves: their degree-zero generic stalks are finite lines
on which wild inertia acts trivially. It assumes the equivariant
generic-fibre comparison for the identity trait.

## Statements

`IsTameLineStalk ℓ ρ` says, for a module `M` over the coefficient ring
`Γ(ℚ̲̄_ℓ)` and an action `ρ` of `Gal(endGenericClosure k/endField k)` on
`M`, that `M` is finite of rank one and that every element of
`endWildInertia k` acts as the identity.

`LocalTameFourierReferenceStalksStatement` asserts this for the
generic stalk actions (`endGenericStalkAction`) of four complexes on
the punctured ends, for every nontrivial additive character `ψ` of the
finite field `k`:

- the constant line in degree zero at `∞'`;
- the Tate twist `tateTwistDerived … (-1)` at `0'`;
- for every primitive `n`-th root of unity `ζ₀` in `k` and every
  nontrivial character `χ` of `ZMod n`, the Kummer–Gauss complex
  `endKummerGaussComplex … χ χ ψ` at `∞'` and
  `endKummerGaussComplex … χ χ⁻¹ ψ` at `0'`.

`LocalTameFourierReferenceStalkReductionStatement` is the implication
`TraitSpecializationTriangleStatement → LocalTameFourierReferenceStalksStatement`,
and `localTameFourierReferenceStalks` proves it.

## Proof

**Sections of the unit on a separably closed point.** For a separably
closed field `F` (given as a commutative ring with `IsField`), the
private equivalence `regularDerivedSectionsLinearEquiv` identifies the
degree-zero cohomology of the derived coefficient sections of the
regular module in degree zero with `Γ(Λ)`. It composes
`pointCoefficientSectionsHomologyIso` (the coefficient sections are
exact on a separably closed point, so they commute with cohomology),
the identification of the degree-zero cohomology of a complex
concentrated in degree zero
(`DerivedCategory.singleFunctorCompHomologyFunctorIso`), and
`regularCoefficientSectionsLinearEquiv`. Any module isomorphic to these
sections is therefore finite of rank one over a nontrivial `Γ(Λ)`
(`finite_finrank_of_iso_regularDerivedSections`, through the abstract
`finite_finrank_of_linearEquiv_self`). Both are stated for an arbitrary
commutative ring object `Λ` and applied to `ℚ̲̄_ℓ`, whose ring of
sections is nontrivial by `nontrivial_Γ_padicAlgClRingObj`.

**The generic fibre.** Let `D` be a complex on a punctured end whose
pullback to the tame closure (`tameEndPoint`) is isomorphic to the
unit. The private theorem
`finite_finrank_traitGenericFibreCohomology_of_tameUnit` computes the
degree-zero cohomology of `traitGenericFibreComplex D`: the generic
fibre of the identity trait maps to the tame closure
(`traitGenericToTame`, with `traitGenericToTame_comp`), so the pullback
of `D` to it is the unit (`leftDerivedUpperStarCompOfEq`,
`leftDerivedUpperStarUnitIso`). The derived lower star to `Spec ℤ`
followed by sections is the derived coefficient sections
(`rightDerivedLowerStarCompCoefficientSectionsIso`), and the generic
fibre is the spectrum of `endGenericClosure k`
(`finiteFourierTargetGenericFibreIso`, transported by
`derivedCoefficientSectionsUpperStarIsoOfIsIso`). The derived unit is
the regular module in degree zero
(`DerivedCategory.singleFunctorObjUnitIso`), and the previous paragraph
applies with `F = endGenericClosure k`.

**The stalk.** `isTameLineStalk_of_tameUnit` uses a comparison
`IsTraitGenericFibreComparison` for `D`: an isomorphism from the
generic-fibre complex to the stalk complex that intertwines
`traitGenericFibreAction` with the stalk action. Cohomology carries
finiteness and rank across this isomorphism. For `σ` in wild inertia,
`traitGenericFibreAction_eq_id_of_tameUnit` shows that the generic-fibre
action of `σ` is the identity; the intertwining relation then says
`cmp ≫ ρ σ = cmp ≫ 𝟙`, and the isomorphism `cmp` cancels.

**The four complexes.** `localTameFourierReferenceStalks` takes the
comparison from `TraitSpecializationTriangleStatement` for each
complex, after checking bounded constructibility:

- the constant line and the Tate twist are bounded constructible as
  single lisse sheaves (`boundedConstructible_singleFunctor_zero_obj`
  with `isLocallyFree_tateTwist`);
- the Kummer–Gauss complex is the pullback along `endUniformizerToGm`
  of the tensor product, on the punctured line over the finite field,
  of the bounded constructible Kummer line and the pullback of the Gauss
  line from the base (`boundedConstructible_endKummerGaussComplex`,
  using `ObjectProperty.prop_tensor`, the monoidal structure of the
  derived pullback and `boundedConstructible_leftDerivedUpperStar_obj_of_scheme`).

The trivializations over the tame closure are
`tameEndPullbackConstantIso`, `tameEndPullbackTateTwistIso` and
`nonempty_tameEndPullbackKummerGaussIso` (for nontrivial `χ` and `ψ`;
the second Kummer–Gauss complex uses `χ⁻¹ ≠ 1`).
