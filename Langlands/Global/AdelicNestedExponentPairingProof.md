# Proof of parameter restriction and projection to `𝔞_{R'}`

Module `Langlands.Global.AdelicNestedExponentPairingProof`, namespace `Langlands.Global`. It
proves the proposition `NestedExponentPairingStatement` (module
`Langlands.Global.AdelicNestedConstantTermExponentStatement`) as the theorem
`nestedExponentPairing` at exactly that type. The axioms used are `propext`,
`Classical.choice` and `Quot.sound`.

## Imports

- `Langlands.Global.AdelicNestedConstantTermExponentStatement`, for the target proposition.
- `Langlands.Global.AdelicPositiveTorusSplitComponentProof`, for `cocharacterFunctional` and
  `cocharacterFunctional_cocharacterMapReal`.
- `Langlands.Global.ArthurParabolicSpacesProof`, for `parabolicSpacesComparison`.
- `Langlands.GroupScheme.Rational.StandardLeviCentralDirectionsProof`, for
  `standardLeviCentralDirections`.

## Sources

This derived statement expresses the compatibility of the Library's restriction of parameters
with the projection used in Arthur's exponent forms. The proof realizes `𝔞_{R'}` inside `𝔞_0`
as the image of the real cocharacters of the split component `A_{R'}`.

- J. Arthur, *The trace formula in invariant form*, Ann. of Math. (2) 114 (1981), §2,
  Lemma 2.2, printed and PDF pp. 15–16. In the summand indexed by `Q ⊇ P`, the exponential
  has exponent `λ_Q(X)`, with `λ_Q` the projection of `λ` onto `𝔞_{Q,ℂ}^*`. Equivalently, it is
  `λ(X_Q)` with the projection applied on the cocharacter side. Source ID
  `arthur-1981-trace-formula-invariant-form`, SHA-256
  `6bdf32990eb33b6d02a7bd858ace66fc85cebe2e97dca1a4be082afd958d3a43`.
- E. Lapid, *On Arthur's asymptotic inner product formula of truncated Eisenstein series*,
  Clay Math. Proc. 13 (2011), formula (11) in the proof of Lemma 5(2), printed p. 321,
  PDF p. 330. The allowed exponents for the truncated pairing are sums of an exponent of the
  first form and a conjugated exponent of the second form at the same parabolic. The restriction
  and conjugation identities here are used to identify these forms after projection.
  Source ID `lapid-2011-asymptotic-inner-product-truncated-eisenstein`, SHA-256
  `760161175f57a28d2e05de1f5638bc205d33123ae95f67ce4296b4b651fa950b`.

## Notation

`F` is a number field and `G` a connected reductive group over `F` with maximal split torus
`ι : T → G` and generic cocharacter `ν`. `𝓕 = StandardParabolicFamily.ofMaximalSplitTorus` is
the canonical family. For a standard index `S` it has the parabolic subgroup `𝓕.P S`, the Levi
subgroup `𝓕.M S` with `l_S : M_S → P_S`, the inclusion `p_S : P_S → G` and the split component
`a_S : A_S → M_S`. `V T = ℝ ⊗ X_*(T)` is `𝔞_0`. For a group `H`,
`ComplexCharacterParameter F H = ℂ ⊗ X(H)`, and `RealCharacterDual F H = Hom(X(H), ℝ)` is `𝔞_H`.
`complexParameterPairing F H` is the pairing of `ℂ ⊗ X(H)` with `Hom(X(H), ℝ)`,
`realCharacterDualMap F A B f : Hom(X(A), ℝ) → Hom(X(B), ℝ)` is the transpose of the restriction
of characters along `f : A → B`, and `parameterRestrict f : ℂ ⊗ X(B) → ℂ ⊗ X(A)` is restriction
of characters along `f`, tensored with `ℂ`.

## Auxiliary results

- `AdelicGroupPoints.parameterRestrict_parameterConj` proves that restriction of parameters
  along `f : H' → H` commutes with `parameterConj`. Conjugation acts on the scalar factor and
  restriction acts on the character factor of the tensor product over `ℤ`. The two composites
  agree on pure tensors `s ⊗ χ` by definition, and tensor induction extends the equality by
  additivity.
- `StandardParabolicFamily.parameterRestrict_splitInclusion_injective` proves that for any
  standard parabolic family and standard index `p`, restriction of parameters along
  `a_p ≫ l_p : A_p → P_p` is injective. Restriction of characters along this map is injective
  (Library `characterRestrict_splitComponent_injective`, applied to the root presentation of the
  family at `p`), and tensoring with the flat `ℤ`-module `ℂ` preserves injectivity
  (`Module.Flat.lTensor_preserves_injective_linearMap`).
- `StandardParabolicFamily.nestedExponentRestrict_parameterConj` shows that for `q ≤ p`,
  `nestedExponentRestrict` commutes with `parameterConj`. Injectivity allows the proof to
  compare their restrictions along `a_p ≫ l_p`. The Library theorem
  `parameterRestrict_nestedExponentRestrict` identifies the restriction of
  `nestedExponentRestrict z` along `a_p ≫ l_p` with the restriction of `z` along
  `A_p → A_q → P_q`, and `parameterRestrict_parameterConj` moves `parameterConj` through both
  restrictions.
- `StandardParabolicFamily.complexParameterPairing_nestedExponentRestrict` gives the pairing
  identity on the root annihilator. Take `q ≤ p`, factorizations `t_q : T → P_q` and
  `t_p : T → P_p` of `ι` (`t_q ≫ p_q = ι`, `t_p ≫ p_p = ι`), and a parameter `z` of `P_q`.
  Let `H ∈ V T` belong to `rootAnnihilator T p`, the subspace on which the simple roots of `p`
  vanish. Then the pairing of `z` with the image of
  `H` in `Hom(X(P_q), ℝ)` (`realCharacterDualMap` along `t_q` of `cocharacterFunctional H`) equals
  the pairing of `nestedExponentRestrict z` with the image of `H` in `Hom(X(P_p), ℝ)`.

  *Proof.* The Library theorem `standardLeviCentralDirections` (second conjunct), applied to the
  closed subgroup `l_p ≫ p_p` representing `standardLevi ι ν p` and to the split component
  `a_p`, gives a map of tori `f : A_p → T` with `f ≫ ι = a_p ≫ l_p ≫ p_p` and
  `f_*(V(A_p)) = rootAnnihilator T p`. So `H = f_* v` for a real cocharacter `v` of `A_p`. Since
  `p_q` and `p_p` are monomorphisms, the identity `f ≫ ι = a_p ≫ l_p ≫ p_p` gives
  `f ≫ t_p = a_p ≫ l_p` and, with the Library identities `nestedSplitComponentHom_parabolic_comp`
  and `nestedParabolicHom_comp`, `f ≫ t_q = (A_p → A_q) ≫ a_q ≫ l_q`. By
  `cocharacterFunctional_cocharacterMapReal`, the functional of `f_* v` is that of `v` transported
  along `f`. Applying `realCharacterDualMap_comp_apply` makes both sides pairings with the functional
  of `v` transported along `A_p → P_q` and `A_p → P_p` respectively. The Library theorem
  `complexParameterPairing_parameterRestrict` moves these maps onto the parameters. The left side
  is the pairing of the restriction of `z` along `A_p → A_q → P_q` with `v`, the right side the
  pairing of the restriction of `nestedExponentRestrict z` along `a_p ≫ l_p` with `v`, and these
  restrictions are equal by `parameterRestrict_nestedExponentRestrict`.
- `ArthurParabolicSpaces.toCharacterDual_eq_realCharacterDualMap` identifies the value of
  `toCharacterDual F ι ν S` at `v` with `realCharacterDualMap` along `torusToParabolic F ι ν S`
  applied to `cocharacterFunctional v`. Both functionals send `χ` to `⟨χ|_T, v⟩` by definition.

## The proof of `nestedExponentPairing`

Let `S ≤ S'` be standard indices of the canonical family, `R = 𝓕.P S ⊆ R' = 𝓕.P S'`, `D`
reflection data and `z` a parameter of `R`.

*Conjugation.* The second conjunct is `nestedExponentRestrict_parameterConj` for `S ≤ S'`.

*Pairing.* Evaluate the two real-linear maps `𝔞_0 → ℂ` at `Y ∈ 𝔞_0` and write
`Y_{R'} = ArthurRelative.levelProjection hG hi ν D S'.1 Y`.

1. `toCharacterDual F ι ν S'.1 Y = toCharacterDual F ι ν S'.1 Y_{R'}`. Indeed `Y − Y_{R'}` lies
   in the span of the coroots of `S'` (Library `ArthurRelative.sub_levelProjection_mem_span`),
   which is the kernel of `toCharacterDual F ι ν S'.1` by the Library theorem
   `parabolicSpacesComparison` (fourth conjunct).
2. `Y_{R'}` lies in `rootAnnihilator T S'` (Library
   `ArthurRelative.levelProjection_mem_rootAnnihilator`).
3. After step 1 the claim reads
   `⟨z, (Y_{R'})_R⟩ = ⟨nestedExponentRestrict z, (Y_{R'})_{R'}⟩`. Rewriting both
   `toCharacterDual` maps with `toCharacterDual_eq_realCharacterDualMap`, this is
   `complexParameterPairing_nestedExponentRestrict` with `t_q = torusToParabolic F ι ν S.1`,
   `t_p = torusToParabolic F ι ν S'.1` (factorizations of `ι` by `torusToParabolic_comp`) and
   `H = Y_{R'}`, which is admissible by step 2.

## Scope

The auxiliary results about injectivity, conjugation and pairing with a nested restriction hold
for an arbitrary standard parabolic family. The final theorem is for the canonical family,
where `toCharacterDual` and `levelProjection` express the two sides of the pairing identity.
