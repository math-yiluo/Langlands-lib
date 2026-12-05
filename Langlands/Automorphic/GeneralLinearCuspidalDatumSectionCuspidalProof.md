# Sections of a cuspidal datum of GL_n are cuspidal along their parabolic: proof

Module `Langlands.Automorphic.GeneralLinearCuspidalDatumSectionCuspidalProof` proves the
proposition `GeneralLinearCuspidalDatumSectionCuspidalStatement` of the module
`Langlands.Automorphic.GeneralLinearCuspidalDatumSectionCuspidalStatement`, as the theorem
`Langlands.Automorphic.DiscreteHeckeIsolation.generalLinearCuspidalDatumSectionCuspidal`.

## Statement

Let `F` be a number field with compact adele quotient, `d : Fin k → ℕ` with
`∑ j, (d j + 1) = n`, `B = cuspidalDatumShape d hd`, `S j` irreducible cuspidal realizations of
`GL_{d j + 1}`, and `φ` a section of the datum (`IsCuspidalDatumSection d hd S φ`). Then for every
standard parabolic `Q` of `GeneralLinearStandardFamily.family F n` strictly contained in the
standard parabolic `P = blockIndex F n B`, the normalized constant term
`g ↦ ∫_{U_Q(F) \ U_Q(𝔸)} φ(u g) du` of `φ ∘ adelicHomeomorph F n` vanishes identically. The
theorem `IsCuspidalDatumSection.isCuspidalAlong` states this for one section; the proposition
follows by applying it to every section.

## Proof

Write `f₀ = φ ∘ adelicHomeomorph F n` and `R = datumRealizations d hd S`. The section `φ` is a
realized scalar section of `B` for `R` (`IsCuspidalDatumSection.mem_realizedSections`).

**Continuity and invariance.** `f₀` is continuous, by `continuous_smoothBlockSection` applied to
`IsCuspidalDatumSection.smoothSection`. `realizedSection_isLeftInvariantUnder_family` shows that
every realized section, read on the group scheme, is left invariant under `U_P(𝔸) M_P(F)` for the
standard parabolic `P` of `B` in the standard family: the invariance for the block parabolic
presentation is `realizedSection_isLeftInvariantUnder_parabolic`, and the two presentations have
the same subgroup `parabolicQuotientSubgroup` by `parabolicQuotientSubgroup_eq_of_range_eq`, since
their radicals and Levi subgroups have equal ranges (`range_iU_comp_p_blockIndex`,
`range_l_comp_p_blockIndex` and the representability of the block subgroup functors).

**Reduction to one cut.** A standard index of the family is a set of simple roots
`e_a - e_{a+1}`, and `blockIndex F n B` is the set of those with `a` not a cut of `B`. If `Q < P`,
some simple root `e_a - e_{a+1}` of `P` is missing from `Q`, so `a` is not a cut of `B`.
`exists_blockShapeSingleCut_eq` writes `a` as the global cut `blockShapeSingleCut B i c` after a
position `c` inside one block `i` of `B` (two adjacent coordinates not separated by a cut lie in
the same block, `Geometric.blockIndex_eq_iff_cut_sides`). With `B'` the shape whose cut set is
`B.cuts` with this cut added and `Q' = blockIndex F n B'`, `exists_singleCut_blockIndex` gives
`Q ≤ Q'` and `blockIndex_singleCut_lt` gives `Q' < P`. Transitivity of constant terms on the
parabolic quotient of `P`, `StandardParabolicFamily.constantTerm_constantTerm_of_parabolicQuotient`,
applies to the continuous and `U_P(𝔸) M_P(F)`-invariant function `f₀`, and gives
`C_Q f₀ = C_Q (C_{Q'} f₀)`. It therefore suffices that `C_{Q'} f₀ = 0`
(`constantTerm_singleCut_eq_zero`); the constant term of the zero function is zero.

**From the constant term to a period.** The radical of `Q'` has the same subgroup functor as the
block unipotent subgroup `blockUnipotent (Fin n) F e` for the weights
`e = standardBlockWeight B'.cuts` (`range_iU_comp_p_blockIndex`, `blockUnipotent_blockShapeWeight`,
`standardBlockWeight_eq_blockShapeWeight`). For a continuous function invariant under the rational
points of a closed subgroup, `subgroupConstantTerm_eq_normalizedFundamentalDomainIntegral` rewrites
the normalized constant term as the normalized Haar period over the chosen rational fundamental
domain (`LeftCosetSpace.normalizedFundamentalDomainIntegral`), for any subgroup functor equal to
the range of the inclusion. The quotient measure is the pushforward of Haar measure restricted to
the fundamental domain, and its normalizer is the inverse Haar mass of that domain.

**Semidirect splitting.** With `w = standardBlockWeight B.cuts`, the weights of `B`, the radical
`N_e` is the semidirect product of the radical `N_w` of `P` and of the complement
`leviUnipotent (Fin n) F e w` inside the Levi of `P`. `refinedPeriod_eq_zero` applies the
semidirect period formula `LeftCosetSpace.Semidirect.normalizedFundamentalDomainIntegral_eq_iterated`
with the inclusions and projection of `GeneralLinearBlockSemidirect`, as in
`GroupSchemeFunctions.normalizedBlockConstantTerm_eq_iterated`. The inner period over `N_w` is the
period of a constant, because `f₀` is left invariant under `N_w(𝔸) = U_P(𝔸)`, and the period of a
constant is the constant (`normalizedFundamentalDomainIntegral_const`, the fundamental domain
having positive finite Haar measure by compactness of the quotient). The outer period over the
complement is transported by `LeftCosetSpace.normalizedFundamentalDomainIntegral_eq_comp_equiv`
along `singleCutLeviAdelicEquiv`, which identifies the complement with the one-cut radical `U` of
the block group `GL_{B.size i}`, rational points included.

**The single-block period.** `singleCutLeviPeriod_eq_zero` shows that the period over `U` of
`t ↦ f₀(ι(t) g)` vanishes, where `ι(t) = leviEmbedding (Pi.mulSingle i y)` with `y` the matrix of
`t`. Write `adelicHomeomorph F n g = p k` with `p` block upper triangular and `k` in the standard
maximal compact subgroup (`exists_parabolic_mul_standardCompact`). Then
`scalarSection_apply_mul` gives `f₀(ι(t) g) = δ^{1/2}(p) · Ψ(Pi.mulSingle i y · m)`, where
`m` is the Levi projection of `p`, `Ψ` is the normalized slice of `φ` at `k`, and the half modulus of
`Pi.mulSingle i y` is one because `y` is upper unitriangular, hence of determinant one
(`leviHalfCharacter_mulSingle_eq_one`). By `mulSingle_mul_eq_update`,
`Pi.mulSingle i y · m = Function.update m i (y m_i)`. The slice `Ψ` is a finite linear combination
of products `∏_j (S j)(v_j)(m_j)`; `exists_cuspidal_update` shows by induction on the span that
`x ↦ Ψ(Function.update m i x)` is the evaluation of one continuous rational-invariant function
`f'` on `GL_{B.size i}(𝔸)` lying in `cuspidalSubrepresentation`, namely a linear combination of
the forms `(S i)(v_i)` with coefficients the values of the other factors. So the period is
`δ^{1/2}(p)` times the period over `U` of `t ↦ f'(y m_i)`
(`normalizedFundamentalDomainIntegral_const_mul`). `oneCutPeriod_eq_zero` identifies this period
with `GroupSchemeFunctions.normalizedBlockConstantTerm` for the weights `oneCutWeight c`
(`normalizedBlockConstantTerm_eq_domain`), these weights with the two-block weights of the sizes
`(c + 1, B.size i - (c + 1))` (`oneCutWeight_eq_twoBlockWeight_val`), and the intrinsic two-block
constant term with the matrix constant term `Langlands.Automorphic.constantTerm` for the normalized
measure `matrixQuotientHaar` (`constantTerm_eq_oneCutBlockConstantTerm`, from
`GroupSchemeFunctions.constantTerm_generalLinearBlock_intrinsic`). Both block sizes are positive,
so this matrix constant term of the cuspidal function `f'` vanishes.

## Origin

The route is the standard argument for Bernstein–Lapid's space `𝒜^cusp_P` outlined in the
statement's Markdown: reduce to a parabolic that splits exactly one block, use left invariance
under `U_P(𝔸)` to reduce to an integral over the two-block radical of that block, and use
cuspidality of the block forms. The measure comparison is done through the Library's normalized
fundamental-domain periods: the semidirect formula of `LeftCosetSemidirectIntegral`, the transport
`normalizedFundamentalDomainIntegral_eq_comp_equiv` of `BlockShapeSingleCutPeriod`, and the
intrinsic two-block comparison of `GeneralLinearIntrinsicConstantTerm`. The single-cut
combinatorics and the embedding of the block radical follow `BlockShapeSingleCut` and
`BlockShapeSingleCutLeviQuotient`. The lemmas `oneCutWeight_eq_twoBlockWeight_val` and
`constantTerm_eq_oneCutBlockConstantTerm` restate, for an arbitrary cut position, the comparison
used in `BlockShapeCuspidalLeviSlice` for the converse direction (cuspidality of Levi slices from
vanishing refined constant terms).

## Sources

- C. Mœglin and J.-L. Waldspurger, *Le spectre résiduel de GL(n)*, Ann. Sci. ÉNS (4) 22 (1989),
  §II.1, p. 643: the cuspidal datum `(M, V)` with `V` an irreducible space of cusp forms on
  `M(k) \ M(𝔸)`, and the induced representation realized on functions `K → V`. Source
  `moeglin-waldspurger-1989-residual-spectrum` (printed page − 603 = PDF page).
- J. Bernstein and E. Lapid, *On the meromorphic continuation of Eisenstein series*, J. Amer.
  Math. Soc. 37 (2024), §6.2, pp. 201–202: the constant terms `C_{P,Q}` and the space `𝒜^cusp_P`
  of `φ ∈ 𝒜_P` with `C_{P,Q} φ = 0` for all `Q ⊊ P`. Source
  `bernstein-lapid-2024-meromorphic-continuation-eisenstein`.
