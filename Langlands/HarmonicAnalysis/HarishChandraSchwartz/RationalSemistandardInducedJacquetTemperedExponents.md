# Tempered central exponents of induced discrete series along semistandard Levis

Lean module: `Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalSemistandardInducedJacquetTemperedExponents`.

Let `p` and `q` be semistandard spectral indices of a connected reductive group `G` over a
nonarchimedean local field `F`, with `M = levi p` and `L = levi q`, and let `λ = rq` be a
cocharacter presentation of `q`. Let `π` be an irreducible admissible representation of
`M(F)`, square integrable modulo the split centre `A_M(F)`, and let `z = λ(t)`, a central
point of `L(F)`, for a unit `t` with `t^n → 0`. The main theorem,
`inducedJacquetTemperedExponentBound`, gives one `r < 1` with the following property. For
every representative `B` of the unitary unramified orbit of `π`, and every central
exponent `χ` of the normalized Jacquet module along `radical q` of `I_P^G B` or of
`I_P^G B~`,

- `‖χ(z)‖ ≤ 1`, and
- `‖χ(z)‖ ≤ r` whenever `‖χ(z)‖ < 1`.

No hypothesis on the ranks of `M` and `L` or on the conjugacy of `M(F)` and `L(F)` is
made, and `q` is arbitrary. Under the rank and nonconjugacy hypotheses, the theorem
`inducedJacquetExponentGap` (module
`RationalSemistandardInducedJacquetExponentGapProof`) gives the strict bound
`‖χ(z)‖ ≤ r` for all these exponents. [Strict version](RationalSemistandardInducedJacquetExponentGapProof.md)

## Declarations (namespace `Langlands.HarishChandraSchwartz.RationalSemistandard`)

- `norm_cocharacterPoints_le_one_of_inducedJacquet` (**the bound by one for one
  representation**). The data are those of `norm_cocharacterPoints_lt_one_of_inducedJacquet`
  without its rank and nonconjugacy hypotheses: represented parabolics `P = M N` (from
  `pp, l, r`) and `Q = L V` (from `qq, lQ, rQ`) whose Levis are the chosen Levi models of
  `p` and `q`, with rational points `parabolic p`, `levi p`, `radical p`, `levi q` and
  `radical q` (hypotheses `eP`, `eM`, `eU`, `eMQ`, `eUQ`); a cocharacter `λ` of `G` with
  `Q` its dynamic parabolic (`hlamL`, `hlamU`); a split component `aL : A_L → L` and a
  cocharacter `muL` of `A_L` with `λ = muL` through `aL`. Let `B'` be a representation of
  `levi p` square integrable modulo `A_M(F)`. Then every generalized eigencharacter `χ` of
  `A_L(F)` on `inducedJacquetModule p q B'` satisfies `‖χ(muL(t))‖ ≤ 1` when `t^n → 0`.
- `inducedJacquetTemperedExponentBound`: the main theorem described above. Its hypotheses
  are `hG : IsConnectedReductive G`, `hi : IsMaximalSplitTorus i`, the indices `p` and `q`,
  the presentation `rq`, a split component `a` of the Levi model of `p` with a Haar
  measure `mu` on `levi p ⧸ A_M(F)`, the representation `π` with
  `IsSquareIntegrableModCentralSubgroup`, the unit `t` with `t^n → 0`, and the central
  point `z` of `levi q` with `z = cocharPoint rq.hom t` in `G(F)`.

## Proofs

**The bound by one.** The proof is that of `norm_cocharacterPoints_lt_one_of_inducedJacquet`
with the final step replaced.

- `B'` is transported to a representation `σ` of the rational points of the Levi model of
  `p` (`leviPointsEquiv`). Square integrability modulo `A_M(F)` moves to the model
  (`isSquareIntegrableModCentralSubgroup_comp_iff`) and becomes square integrability
  modulo the full centre (`centralSubgroupCoefficientLpComparison`), because the centre is
  compact modulo the split component (`compactSpace_center_quotient_splitComponent`).
- `inducedJacquetComponentEquiv` moves the eigencharacter `χ` to `r_Q i_P σ`.
- `representedGeometricLemma` writes `r_Q i_P` as glued from pieces, and
  `norm_cocharacterPoints_le_one_of_isGluedFrom` (module
  `Langlands.Representation.Exponents.GeometricLemmaTemperedExponentBound`) gives the
  bound. [Non-strict bound](../../Representation/Exponents/GeometricLemmaTemperedExponentBound.md)

**The theorem.** Steps 1, 2, 4 and 5 are those of `inducedJacquetExponentGap`.

1. *Parabolic data.* `CocharacterPresentation.ofCoverage` gives a cocharacter presentation
   of `p`. Applied to it and to `rq`, `exists_parabolicDatum_of_centralizer_eq` gives
   represented parabolics `P = M N` and `Q = L V` whose Levis are the chosen Levi models,
   and identifies their rational points with `parabolic p`, `levi p`, `radical p`,
   `levi q` and `radical q`.
2. *The point `z`.* `exists_isSplitComponent` gives a split component `aL : A_L → L`, and
   `exists_cocharacter_factor_of_dynamicCentralizer` gives `muL` with `λ = muL` through
   `aL`. The map `componentLeviMap` takes values in the centre of `levi q`
   (`splitComponentPointsMap_mem_center`), giving `jC : A_L(F) →* Z(levi q)`, and
   `jC(muL(t)) = z` (`splitComponentPointsMap_cocharacterPoints`). By
   `isGeneralizedEigencharacter_comp_of_isCentralExponent`, every central exponent `χ` of
   an induced Jacquet module gives the generalized eigencharacter `χ ∘ jC` of `A_L(F)`.
3. *Bound by one.* For every `B''` square integrable modulo `A_M(F)` and every central
   exponent `χ` of `inducedJacquetModule p q B''`,
   `norm_cocharacterPoints_le_one_of_inducedJacquet` gives `‖χ(z)‖ ≤ 1`.
4. *Finiteness.* `exists_finite_inducedJacquet_exponentNorms` is applied at `muL(t)` to `π`,
   giving a finite set `R1`, and to its smooth contragredient
   `IrreducibleAdmissibleRep.contragredient π`, giving a finite set `R2`. The
   contragredient uses that `levi p` has a cofinal family of compact open subgroups,
   because it is closed in `G(F)`.
5. *The constant `r`.* `exists_lt_one_forall_le` gives `r < 1` bounding the finitely many
   elements of `R1 ∪ R2` that are smaller than one.
6. *Each representative.* Let `B` be a representative of the orbit. Then `B` is isomorphic
   to the twist of `π` by `φ`, the image of a unitary unramified character `ψ0`, and `B` is
   square integrable modulo `A_M(F)` (`unitaryOrbitRepresentative_isDiscreteSeries`).
   - For an exponent of `I_P^G B`, step 4 places `‖χ(z)‖` in `R1`, and step 3 applies to
     `B`.
   - For an exponent of `I_P^G B~`, `B~` is square integrable
     (`IsSquareIntegrableModCentralSubgroup.smoothContragredient`, with the inversion
     invariance `isInvInvariant_splitCenterHaar`), so step 3 applies to `B~`. The
     isomorphism `B~ ≅ π~ ⊗ φ⁻¹` (`SmoothRep.contragredientIso`,
     `SmoothRep.contragredientTwistIso`), with `φ⁻¹` the image of `ψ0⁻¹`, places `‖χ(z)‖`
     in `R2`.

   In both cases `‖χ(z)‖ ≤ 1`, and `‖χ(z)‖ ≤ r` when `‖χ(z)‖ < 1`, by step 5.

## Mathematical origin

The bound by one is Casselman's temperedness criterion for `I_P^G B` (Waldspurger,
Proposition III.2.2 and Lemma III.2.3, printed pp. 265–267), evaluated at a point of the
split centre of `L` in the closed negative chamber of `radical q`; see the Markdown of
`GeometricLemmaTemperedExponentBound` for the argument. The uniform gap below one over the
unitary unramified orbit comes from the finiteness of exponent norms over unitary
unramified twists (`unitaryInducedJacquetExponentNormSet_finite`, module
`UnitaryInducedJacquetNorms`).

The two kinds of exponent correspond to Waldspurger's decomposition of the Jacquet module
of a tempered representation (III.3, printed p. 267) into its weak part `V^w_P`, the sum
over the exponents with `Re(χ) = 0`, and its positive part `V^+_P`, the sum over the others.
At the point `z`, the first have `‖χ(z)‖ = 1`, and the theorem bounds the second by `r < 1`
uniformly over the orbit.

[Waldspurger (2003), III.2.2, III.2.3 and III.3, printed pp. 265–267](https://doi.org/10.1017/S1474748003000082)
