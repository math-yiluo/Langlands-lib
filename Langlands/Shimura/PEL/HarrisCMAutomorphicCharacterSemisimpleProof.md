# Semisimplicity of Harris automorphic forms with a positive real central character

`cmHarrisAutomorphicCharacterSemisimple` proves the proposition
`CMHarrisAutomorphicCharacterSemisimpleStatement D C` of the module
`HarrisCMAutomorphicCharacterSemisimpleStatement`. If `A` is a division
algebra, then for every character `χ` of the positive real scalars
`ℝ_{>0}`, the finite-adelic group `G(𝔸_f)` acts semisimply by right
translation on the automorphic forms `V_χ` of the Harris similitude
group on which `ℝ_{>0}` acts through `χ`.

Classically this follows from the decomposition of
`L²(Z(𝔸) G(ℚ) \ G(𝔸))_χ` for a compact quotient into a discrete sum of
irreducible representations with finite multiplicities, whose admissible
vectors are the automorphic forms (Borel and Jacquet, *Automorphic forms
and automorphic representations*, Corvallis 1979, part 1, §4.6, printed
pp. 196–197). The same reference, §5.10, printed p. 201, gives the
algebraic argument for function fields. A twist by a power of `|x|`
makes the central character unitary. Then `∫ f · conj g` over
`Z(𝔸) G(F) \ G(𝔸)` is a positive invariant Hermitian form, and
admissibility gives the decomposition into irreducibles. The proof here
follows that argument without the twist. Restricting forms to the
norm-one group `G(𝔸)¹` gives a definite form on which `G(𝔸_f)` acts by
similitudes. Admissibility then gives orthogonal complements.

## Lemma

`exists_smallCMLevel_inverseOpposite_normal`: for sufficiently small
levels `U, V` there is a sufficiently small level `W` such that
`inverseOpposite W ≤ inverseOpposite U ⊓ inverseOpposite V` and
`inverseOpposite U` normalizes `inverseOpposite W`. `W` is the level of
`CompactOpenLevel.normalRefinement U V`, which is sufficiently small as a
subgroup of `U` (`LevelSufficientlySmall.mono`). The normality in `U`
becomes normality of the `inverseOpposite` levels after the inversion
`g ↦ op g⁻¹`.

## Proof of the theorem

The statement takes neither `[IsCMField F]` nor `[Module.Finite ℚ A]`
as an argument, so the theorem omits both section instances. The proof
first derives them from the data. `F` is a totally complex quadratic
extension of the totally real field `E`, hence a CM field
(`IsCMField.ofCMExtension`). `A` is finite over `ℚ`
(`CentralSimpleUnitaryData.finite_rat`). Both classes are propositions,
so these instances agree with any others. The module also gives
`Field.instIsLocalRing` local priority. Then the hidden instance argument
of `[IsQuadraticExtension E F]` is elaborated as in the statement's
module, and the theorem's type is literally the statement.

The proof then applies
`Langlands.SimilitudeFormSemisimple.isSemisimpleRepresentation_of_similitudeForm`
to the finite-adelic action on `V_χ` with the following data.

- **Form.** `G(ℚ) \ G(𝔸)¹` is compact for a division algebra
  (`compactSpace_cmHarrisAdelicNormOneQuotient`). Take the Petersson form
  `cmHarrisPeterssonForm χ`. It is definite
  (`cmHarrisPeterssonForm_definite`), and every `h ∈ G(𝔸_f)` acts on it by
  a similitude (`cmHarrisPeterssonForm_finiteAction`).
- **Subgroups.** `𝒦` is the set of levels `inverseOpposite U` for
  sufficiently small levels `U`. Every form is fixed by an open subgroup
  (`exists_isOpen_automorphicFiniteAction_eq`). Every open subgroup
  contains some `inverseOpposite U`
  (`SmallLevelGaloisTower.exists_inverseOpposite_le`; small levels exist
  by `nonempty_smallLevelCategory`). The refinement condition is
  `exists_smallCMLevel_inverseOpposite_normal`.
- **Admissible pieces.** `exists_harrisNormOneAdaptedCasimir` gives a
  Casimir-adapted family `Y_1, …, Y_m` spanning the kernel of the real
  multiplier differential. With `T` the sum of the squares of their
  actions, the pieces are `ker p(T)` for monic polynomials `p`
  (`cmHarrisCharacterSquareSumKernel`).
  - They are `G(𝔸_f)`-stable
    (`cmHarrisCharacterSquareSumKernel_finiteAction_mem`).
  - They cover `V_χ` (`exists_monic_aeval_cmHarrisCharacterSquareSum`).
  - Their vectors fixed by each `inverseOpposite U` are
    finite-dimensional
    (`finiteDimensional_cmHarrisCharacterSquareSumKernel_fixed`).
