# Nonunitary Jacquet exponents of induced discrete series along nonconjugate Levis: proof

Lean module: `Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalSemistandardInducedJacquetExponentGapProof`.

`Langlands.HarishChandraSchwartz.RationalSemistandard.inducedJacquetExponentGap` proves
exactly `InducedJacquetExponentGapStatement.{u, uV} (F := F) (i := i)` (module
`RationalSemistandardInducedJacquetExponentGap`), with independent universes `u` and `uV`.
Its axioms are `propext`, `Classical.choice` and `Quot.sound`.
[Statement](RationalSemistandardInducedJacquetExponentGap.md)

The statement is as follows. Let `p` and `q` be semistandard spectral indices, with
`M = levi p`, `L = levi q`, and a cocharacter presentation `λ = rq` of `q`. Suppose
`rank L ≤ rank M` and that `M(F)` and `L(F)` are not conjugate. Let `π` be an irreducible
admissible representation of `M(F)`, square integrable modulo the split centre `A_M(F)`,
and let `z = λ(t)` with `t^n → 0`. Then one `r < 1` bounds `‖χ(z)‖` for every central
exponent `χ` of the normalized Jacquet module along `radical q` of `I_P^G B` or of
`I_P^G B~`, for every representative `B` of the unitary unramified orbit of `π`.

## Declarations

### Generic lemmas (namespace `Langlands`)

- `isGeneralizedEigencharacter_center_of_isCentralExponent`: a central exponent `χ` of
  `ρ` is a generalized eigencharacter of the restriction of `ρ` to the centre.
- `isGeneralizedEigencharacter_comp_of_isCentralExponent`: let `j : C →* H` take central
  values, and let `χ` be a central exponent of `ρ`. Then `χ ∘ j` (through the
  corestriction of `j` to the centre) is a generalized eigencharacter of `ρ ∘ j`.
- `WeylSections.isInvInvariant_map_continuousMulEquiv` transports inversion invariance of a measure along a topological group isomorphism. [Semistandard character measures](RationalSemistandardCharacterMeasure.md)

### Literal Levi comparison (namespace `Langlands.Aubert.General.RepresentedParabolic`)

These are for a represented parabolic `P = M U` of `G`, where `M(k)` is identified with
its image `pointImage (l ≫ p)` in `G(k)` by `leviPointsEquiv`.

- `literalLeviInductionEquiv`: inducing the pullback to `M(k)` of a representation of the
  image is equivalent to inducing the representation of the image itself
  (`inductionFunctor`).
- `literalJacquetInductionComponentEquiv`: after the normalized Jacquet functor along a
  second represented parabolic `Q = L V`, the same comparison holds as representations of
  `A(k)`, for any `a : A → L`. On the literal side `A(k)` acts through
  `splitComponentPointsMap`.

### Comparison with the semistandard Levis (namespace `Langlands.HarishChandraSchwartz.RationalSemistandard`)

Here `P = M N` (from `pp, l, r`) and `Q = L V` (from `qq, lQ, rQ`) are represented
parabolics with Levi the chosen Levi models of `p` and `q`. Their rational points are
`parabolic p`, `levi p`, `radical p`, `levi q` and `radical q` (hypotheses `eP`, `eM`,
`eU`, `eMQ`, `eUQ`). `aL : A_L → L` is a map of group schemes.

- `componentLeviMap`, `componentLeviMap_coe`: the map `A_L(F) → levi q` on rational
  points, and its value in `G(F)`.
- `inducedJacquetComponentEquiv`: restricted to `A_L(F)`, `inducedJacquetModule p q B'` is
  equivalent to `r_Q i_P` (`leviJacquetInductionFunctor`) of the transport of `B'` to the
  rational points of the Levi model of `p`. The proof composes
  `literalJacquetInductionComponentEquiv`, `normalizedInductionSubgroupCongrEquiv` and
  `normalizedJacquetComponentCongrEquiv` (module `StandardUnitaryInducedJacquetNorms`).
- `norm_cocharacterPoints_lt_one_of_inducedJacquet` (**strictness for one
  representation**): add the rank and nonconjugacy hypotheses of the statement, the
  assumptions that `Q` is the dynamic parabolic of `λ` and that `λ = mu_L` through the
  split component `aL`, and a representation `B'` of `levi p` square integrable modulo
  `A_M(F)`. Then every generalized eigencharacter `χ` of `A_L(F)` on
  `inducedJacquetModule p q B'` satisfies `‖χ(mu_L(t))‖ < 1` when `t^n → 0`.
- `exists_finite_inducedJacquet_exponentNorms` (**finitely many norms over an orbit**): let
  `τ0` be an irreducible admissible representation of `levi p` and `t0` a point of
  `A_L(F)`. A finite set of reals contains `‖χ(t0)‖` for every generalized eigencharacter
  `χ` of `A_L(F)` on `inducedJacquetModule p q B'`, for every `B'` equivalent to the twist
  of `τ0` by a unitary unramified character of `levi p`.
- `isInvInvariant_splitCenterHaar`: every Haar measure on `levi p ⧸ A_M(F)` is inversion
  invariant.
- `inducedJacquetExponentGap`: the theorem.

## Proofs

**Strictness.** The proof transports `B'` to a representation `σ` of the rational points
of the Levi model, using the topological isomorphism onto `levi p`.

- Square integrability modulo `A_M(F)` moves to the model
  (`isSquareIntegrableModCentralSubgroup_comp_iff`). It then becomes square integrability
  modulo the full centre (`centralSubgroupCoefficientLpComparison`), because the centre is
  compact modulo the split component (`compactSpace_center_quotient_splitComponent`).
- `inducedJacquetComponentEquiv` moves the eigencharacter `χ` to `r_Q i_P σ`.
- `representedGeometricLemma` writes `r_Q i_P` as glued from pieces.
- The maximal split tori `semistandardLeviSplitTorus` of both models lie over `i`, so the
  rank hypothesis has the form required by `norm_cocharacterPoints_lt_one_of_isGluedFrom`
  (module `Langlands.Representation.Exponents.GeometricLemmaNonconjugateExponentBound`).
  That theorem gives the bound. [Strict bound](../../Representation/Exponents/GeometricLemmaNonconjugateExponentBound.md)

**Finiteness.** Transport `τ0` to the representation `σ` of the rational points of the
Levi model; `σ` stays irreducible and admissible.

- A unitary unramified character `ψ0` of `levi p`, composed with the isomorphism, is a
  unitary unramified character `ψ₁` of the model: the common kernel of the model's
  rational norm characters maps into the common kernel of the norm characters of
  `levi p`.
- The given equivalence `B' ≃ τ0 ⊗ φ` (with `φ = ψ0` pointwise) becomes an equivalence of
  the transported `B'` with `σ ⊗ ψ₁`. Composing with `inducedJacquetComponentEquiv` and
  the functors `leviInductionFunctor` and `leviJacquetFunctor` puts `‖χ(t0)‖` in
  `unitaryInducedJacquetExponentNormSet σ t0`.
- That set is finite by `unitaryInducedJacquetExponentNormSet_finite` (module
  `UnitaryInducedJacquetNorms`), since an irreducible `σ` has finite length.

**Inversion invariance.** A Haar measure on `levi p ⧸ A_M(F)` is the image, under
`quotientContinuousMulEquiv`, of a Haar measure on the quotient of the model's rational
points by its split component. That measure is inversion invariant by
`rationalSplitCentralQuotientHaar_invariant`, and `WeylSections.isInvInvariant_map_continuousMulEquiv`
carries the invariance across.

**The theorem.**

1. *Parabolic data.* `CocharacterPresentation.ofCoverage` gives a cocharacter presentation
   of `p`. Applied to it and to `rq`, `exists_parabolicDatum_of_centralizer_eq` gives
   represented parabolics `P = M N` and `Q = L V` whose Levis are the chosen Levi models,
   and identifies their rational points with `parabolic p`, `levi p`, `radical p`, `levi q`
   and `radical q`.
2. *The point `z`.* `exists_isSplitComponent` gives a split component `aL : A_L → L`, and
   `exists_cocharacter_factor_of_dynamicCentralizer` gives `mu_L` with `λ = mu_L` through
   `aL`.
   - The map `componentLeviMap` takes values in the centre of `levi q`
     (`splitComponentPointsMap_mem_center`), giving `jC : A_L(F) →* Z(levi q)`.
   - With `t0 = mu_L(t)`, `jC t0 = z` (`splitComponentPointsMap_cocharacterPoints` and the
     hypothesis on `z`).
   - By `isGeneralizedEigencharacter_comp_of_isCentralExponent`, every central exponent `χ`
     of an induced Jacquet module gives the generalized eigencharacter `χ ∘ jC` of `A_L(F)`.
3. *Strictness.* For every `B''` square integrable modulo `A_M(F)` and every central
   exponent `χ`, `norm_cocharacterPoints_lt_one_of_inducedJacquet` gives `‖χ(z)‖ < 1`.
4. *Finiteness.* `exists_finite_inducedJacquet_exponentNorms` is applied at `t0` twice:
   - to `π`, giving a finite set `R1`;
   - to its smooth contragredient `π~`, giving a finite set `R2`.

   The contragredient is `IrreducibleAdmissibleRep.contragredient`. It uses that `levi p`
   has a cofinal family of compact open subgroups, because it is closed in `G(F)`.
5. *The constant `r`.* `exists_lt_one_forall_le` gives `r < 1` bounding the finitely many
   elements of `R1 ∪ R2` that are smaller than one.
6. *Each representative.* Let `B` be a representative of the orbit. Then `B` is
   isomorphic to the twist of `π` by `φ`, the image of a unitary unramified character `ψ0`,
   and `B` is square integrable modulo `A_M(F)`
   (`unitaryOrbitRepresentative_isDiscreteSeries`).
   - For an exponent of `I_P^G B`, step 4 places `‖χ(z)‖` in `R1` and step 3 makes it
     smaller than one.
   - For an exponent of `I_P^G B~`, `B~` is square integrable
     (`IsSquareIntegrableModCentralSubgroup.smoothContragredient`, which needs the
     inversion invariance above). `B~ ≅ π~ ⊗ φ⁻¹` comes from `SmoothRep.contragredientIso`
     and `SmoothRep.contragredientTwistIso`, and `φ⁻¹` is the image of `ψ0⁻¹`. So
     `‖χ(z)‖` lies in `R2` and is smaller than one.

   In both cases `‖χ(z)‖ ≤ r`.

## Provenance

The statement's Markdown gives the source: the end of Waldspurger's proof of VI.4.1(i),
with the geometric lemma of Bernstein and Zelevinsky and Casselman's criterion.

This proof follows that argument. The geometric-lemma and Casselman steps are in
`Langlands.Representation.Exponents.GeometricLemmaNonconjugateExponentBound`. The
uniformity over the orbit comes from the finiteness of exponent norms over unitary
unramified twists (`unitaryInducedJacquetExponentNormSet_finite`). The contragredient case
uses the isomorphism `(B ⊗ φ)~ ≅ B~ ⊗ φ⁻¹` and the square integrability of `B~`. It
therefore needs no comparison of `(I_P^G B)~` with `I_P^G B~`.
