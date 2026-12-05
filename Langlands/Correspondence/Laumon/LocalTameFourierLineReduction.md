# Reduction of the tame local Fourier line case to the character formulas

Laumon (1987), (2.5.3), printed pp. 165–167, proves the tame case after
passing to an algebraically closed field of constants by (2.5.2); there a tame
rank-one input is the constant line or a Kummer line, whose local Fourier
transforms are given by the explicit formulas of Proposition (2.5.3.1). Over
the finite field `k` itself, a tame rank-one input is a line from the
constants tensored with the constant line or a Kummer line, and in the phase
`(0,∞')` the local transform of such a tensor product is the transform of the
second factor tensored with the same unramified line; Laumon uses both facts
in (3.5.3.1), printed p. 198. This file carries out the resulting reduction
for the property `HasTameLocalFourierStalk` in all three phases, keeping the
arithmetic actions. The decomposition, the character formulas, the ranks of
the reference stalks and the compatibility with tensoring by a line from the
constants (in every phase) are hypotheses.

## Statements

- `isIso_map_of_isFunctorial`: a system of
  vanishing-cycles maps satisfying `IsFunctorial` sends isomorphisms to
  isomorphisms. The inverse is the map of the inverse, by the identity and
  composition laws in `IsFunctorial`.
- `isIso_localFourierStalkMap`: for a local Fourier system `S`, the stalk map
  `localFourierStalkMap ℓ ψ φ S e.hom` of an isomorphism `e` of inputs is an
  isomorphism.
- `hasTameLocalFourierStalk_of_lisseIso`: `HasTameLocalFourierStalk ℓ ψ φ S`
  passes from `B` to `A` along an isomorphism `A ≅ B` of lisse sheaves on the
  punctured end.
- `TameLocalFourierBaseLineTensorStatement`: the property is preserved by
  tensoring with a line from the constants. Take a nontrivial additive character
  `ψ` of the finite field `k`, a phase `φ`, a local Fourier system `S`, a lisse
  sheaf `V` on the punctured end, and a lisse sheaf `U` on `Spec k` whose
  monodromy representation over `endConstants k` has rank one. If `V` has the
  property, so does `fieldLisseTensor ℓ V (U.upperStar ℓ (puncturedEndToBase k .zero))`.
  This file states this proposition and does not prove it.
- `TameLocalFourierLineReductionStatement`: the implication
  `TameLisseLineDecompositionStatement → LocalFourierTameCharacterStatement →
  LocalTameFourierReferenceStalksStatement → TameLocalFourierBaseLineTensorStatement →
  TameLocalFourierLineStatement`. `tameLocalFourierLineReduction` proves it, using
  only the standard axioms.

## Proof

**Transport along isomorphisms.** The stalk map of `S` is the map of
vanishing cycles of `S.1`, preceded by functors and followed by the
degree-one cohomology of the point complex. All of these send isomorphisms to
isomorphisms. The system `S.1` does so by
`isIso_map_of_isFunctorial`, since `S.2.1` is its
functoriality. For an isomorphism `e : A ≅ B` of lisse sheaves, the input
isomorphism is the image of `e` under the inclusion of lisse sheaves, the
equivalence `adicSheafEquivCondensedMod` and the degree-zero functor.
Then:

- finiteness and rank transfer across the resulting isomorphism of stalks;
- the geometric ranks of `A` and `B` agree, by `FiniteRepresentation.equivOfIso`
  applied to the monodromy functor;
- the stalk map intertwines the wild actions
  (`localFourierLisseMap_wild_equivariant`). If wild inertia acts trivially on
  the stalk of `B`, cancelling the isomorphism shows that it acts trivially on
  the stalk of `A`.

**Lines in the first two phases.** By the private lemma
`IsTameLineStalk.of_equivariantlyIsomorphic`, an action equivariantly isomorphic
(`IsEquivariantlyIsomorphic`) to a tame line stalk (`IsTameLineStalk`) is again
one. A tame line stalk of the Fourier transform of an input of geometric rank
one has the property in the phases `F^(0,∞')` and `F^(∞,0')`, where
`tameFourierRank` is the identity. The unit has rank one
(`finrank_globalSections_upperStar_adicConstantSheaf`). A nontrivial Kummer
line at an end has rank one by `fieldMonodromy_endKummerSheaf_of_root`,
applied to an `n`-th root of the uniformizer from `exists_endUniformizer_root`.
Here `n` is prime to the characteristic of `k` because `k` contains a primitive
`n`-th root of unity.

**Zero stalks in the third phase.** The ring `Γ(ℚ̲̄_ℓ)` is nontrivial (the
private `nontrivial_globalSections`, from
`Profinite.PadicAlgCl.one_ne_zero_end_regular`). So a zero stalk is finite of
rank zero, which is `tameFourierRank .infinityInfinity`, and every endomorphism
of it is the identity.

**The three phases.** Let `V` be a tame lisse line. The decomposition at an
end `e` writes `V` as `L ⊗ U_e`. Here `U_e` is the pullback of a rank-one line
`U` from the constants, and `L` is the unit or a nontrivial Kummer line
`endKummerSheaf k ℓ n hζ₀ e χ`. If `L` has the property, the tensor hypothesis
gives it for `L ⊗ U_e`, and transport along `V ≅ L ⊗ U_e` gives it for `V`. The
end `e` is chosen to match `LocalFourierTameCharacterStatement`:

- `F^(0,∞')`, end `0`: the character formulas identify the transforms of the
  unit and of the Kummer line at `0` with the generic stalks of the constant
  line and of `endKummerGaussComplex … χ χ ψ` at `∞'`;
- `F^(∞,0')`, end `∞`: they identify the transforms of the unit and of the
  Kummer line at `∞` with the generic stalks of the Tate twist
  `tateTwistDerived … (-1)` and of `endKummerGaussComplex … χ χ⁻¹ ψ` at `0'`;
- `F^(∞,∞')`, end `∞`: they say that the transforms of the unit and of the
  Kummer line at `∞` vanish.

In the first two phases, `LocalTameFourierReferenceStalksStatement` says that
these reference stalks are tame line stalks. In the third phase, the zero
stalks have the property directly.
