# The continued Borel constant term of the Kazhdan–Patterson Eisenstein series: reduction

The module `Langlands.Covering.KazhdanPatterson.KPContinuedConstantTermReduction` reduces
`KPContinuedConstantTermStatement` (module
`Langlands.Covering.KazhdanPatterson.KPContinuedConstantTermStatement`) to two statements of the
Library and proves the reduction. It has, in the namespace `Langlands.KazhdanPatterson`:

- `kpContinuedConstantTermProperties_of_intertwiningContinuation`, a theorem: for a cover given by
  restricted-product cocycle data with a finite coefficient group, a Haar measure `μ` on `𝔸_K`
  with `IsCovolumeOneAdeleHaar μ`, `KPContinuedConstantTermMeromorphyProperties` and continuations
  of the intertwining integrals imply `KPContinuedConstantTermProperties`;
- `KPContinuedConstantTermReductionStatement`, a `Prop`-valued definition: the implication
  `KPContinuedConstantTermMeromorphyStatement → KPCoverSmoothSectionsStatement →
  KPContinuedConstantTermStatement`, at one universe `u`;
- `kpContinuedConstantTermStatement_of_smoothSections`, a theorem proving
  `KPContinuedConstantTermReductionStatement`.

The module proves neither `KPContinuedConstantTermMeromorphyStatement` (module
`Langlands.Covering.KazhdanPatterson.KPExceptionalConstantTermReduction`) nor
`KPCoverSmoothSectionsStatement` (module
`Langlands.Covering.KazhdanPatterson.KPCoverEisensteinInstance`).

## The inputs

`KPContinuedConstantTermProperties` has four clauses: (1) the coefficients `Mw w` are meromorphic
with one domain `DM`; (2) on the chamber where `λ + Re ν - ρ` is dominant they are the
intertwining integrals divided by the height character, `I_w (F ν) g = ‖t‖^{wν} Mw w ν g`; (3)
the constant term `ν ↦ borelConstantTerm (Eis ν f) g` of the continued series is meromorphic with
the domain `U` of the series; (4) at `ν ∈ U ∩ DM` the constant term is
`∑_w flatBorelFamily (Mw w ν) (wν) g`.

Clause 3 is `KPContinuedConstantTermMeromorphyProperties` word for word; it is the hypothesis
`hMer` and is used as given. For clauses 1 and 2 the theorem
`kpContinuedConstantTermProperties_of_intertwiningContinuation` assumes (hypothesis `hM`) that for
every admissible `ω` with real exponent `λ`, every section `f ∈ 𝓕₀(ω)` and every permutation `w`
there are a function `M'` and a set `UM` with `ν ↦ M' ν g` meromorphic with domain `UM` for every
`g`, and `I_w (F ν) g = ‖t‖^{wν} M' ν g` for `Re ν` sufficiently regular
(`IsKPIntertwiningContinuation`). This is Bernstein–Lapid, Theorem 2.3 (3) (J. Bernstein and
E. Lapid, *On the meromorphic continuation of Eisenstein series*, J. Amer. Math. Soc. 37 (2024),
source `bernstein-lapid-2024-meromorphic-continuation-eisenstein`), for all sections; for the
Kazhdan–Patterson cover it is part of `KPCoverSmoothIntertwiningMeromorphicContinuation`, the
second conjunct of `KPCoverSmoothSectionsStatement`. No other part of
`KPCoverSmoothSectionsStatement` is used.

## The proof

Fix `ω`, its real exponent `λ`, a continuation `Eis` with domain `U`, and `f ∈ 𝓕₀(ω)`; let `F` be
the flat family `flatBorelFamily p f` through `f` and `C = kpEisensteinConvergenceSet λ` the
chamber of absolute convergence, an open convex set.

**Coefficients (clauses 1 and 2).** For each `w` take `M' w` and `UM w` from `hM`, and set

`Mw w = kpChamberGlue λ (ν ↦ kpNormalizedIntertwining w (F ν) ν) (M' w)`,

the normalized intertwining integral `ν ↦ I_w (F ν) / ‖t‖^{wν}` on `C` and `M' w` elsewhere. By
`isMeromorphicOn_kpChamberGlue_kpNormalizedIntertwining` (module
`Langlands.Covering.KazhdanPatterson.KPEisensteinChamberGluing`), `ν ↦ Mw w ν g` is meromorphic
with domain `UM w ∪ C`: the normalized integral is holomorphic on `C` and agrees there with
`M' w` where `M' w` is holomorphic, by the identity theorem from the sufficiently regular
parameters. The domain is `DM = ⋂_w (UM w ∪ C)`, a finite intersection of open dense sets, and
`IsMeromorphicOn.restrict_domain` restricts each coefficient to it. Clause 2 holds for every flat
family `G` through `f`, since `G = F` (`IsFlatBorelFamily.eq_flatBorelFamily`), `Mw w ν` is the
normalized integral for `ν ∈ C` (`kpChamberGlue_of_mem`), and
`borelIntertwiningIntegral_eq_mul_kpNormalizedIntertwining` gives
`I_w (F ν) g = ‖t‖^{wν} · kpNormalizedIntertwining w (F ν) ν g` for every Iwasawa diagonal `t`.

**Expansion (clause 4).** Fix `g` and let `t₀` be the chosen Iwasawa diagonal of the image of
`g`, so that `flatBorelFamily (Mw w ν) (wν) g = ‖t₀‖^{wν} Mw w ν g`. The right side
`R(ν) = ∑_w ‖t₀‖^{wν} Mw w ν g` is meromorphic with domain `DM`: each height character
`ν ↦ ‖t₀‖^{wν}` is entire (`differentiable_borelHeightCharacter`), so meromorphic with domain
`ℂʳ`, and `IsMeromorphicOn.mul` and `isMeromorphicOn_sum` give the product and the sum. The left
side `L(ν) = borelConstantTerm (Eis ν f) g` is meromorphic with domain `U` by clause 3. For
`ν ∈ C`, `Eis ν f = E(·, F ν)` by the defining property of `Eis`, so
`L(ν) = ∑_w I_w (F ν) g` by the Borel expansion in the range of absolute convergence
(`kpBorelConstantTerm_kpEisensteinSeries_flatBorelFamily`, module
`Langlands.Covering.KazhdanPatterson.KPEisensteinFlatBorelExpansion`; Kazhdan–Patterson,
Proposition II.1.2), and `I_w (F ν) g = ‖t₀‖^{wν} Mw w ν g` as above, so `L(ν) = R(ν)`. The set
`C` is open and nonempty (`exists_mem_kpEisensteinConvergenceSet_isKPRegularParameter`), so the
identity theorem `IsMeromorphicOn.eq_of_eqOn_isOpen` (module
`Langlands.Analysis.Meromorphic.IdentityTheorem`) gives `L(ν) = R(ν)` for every `ν ∈ U ∩ DM`.

**The measure.** The constant-term clauses do not involve the measure; the intertwining integrals
use the given `μ`, which is the measure asserted in the conclusion.

**The Kazhdan–Patterson cover.** `kpContinuedConstantTermStatement_of_smoothSections` takes the
data of `KPContinuedConstantTermStatement`, the measure `adeleCovolumeHaar K`
(`isCovolumeOneAdeleHaar_adeleCovolumeHaar`, module `Langlands.Covering.AdeleCovolumeHaar`), the
meromorphy hypothesis from `KPContinuedConstantTermMeromorphyStatement` for the same data, and,
for each `ω`, `f` and `w`, the continuation of `M(w, ν) f` given by
`KPCoverSmoothIntertwiningMeromorphicContinuation` for the conjugate character
`kpEisensteinWeylCharacter w ω` (`isConjugateCharacter_iff_kpEisensteinWeylCharacter`). The
coefficient group `μ_n(K)` is finite.

## Sources

- D. A. Kazhdan and S. J. Patterson, *Metaplectic forms*, Publ. Math. IHÉS 59 (1984), 35–142,
  source `kazhdan-patterson-1984-metaplectic-forms` (PDF page = printed page − 33): §II.1, p. 110,
  Proposition II.1.2 (the constant term in the range of convergence), and p. 111, Theorem II.1.3
  (the continued intertwining operators).
- J. Bernstein and E. Lapid, *On the meromorphic continuation of Eisenstein series*, J. Amer.
  Math. Soc. 37 (2024), source `bernstein-lapid-2024-meromorphic-continuation-eisenstein`:
  Theorem 2.3 (3).
