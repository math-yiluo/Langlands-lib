# Periodicity of the lattices `𝔤_{x,r}` (KP 13.3.1): proof

Lean module: `Langlands.Geometry.Building.KPMoyPrasadLiePeriodicProof`.

## Result

`moyPrasadLiePeriodic : MoyPrasadLiePeriodicStatement.{u}` proves the statement
`MoyPrasadLiePeriodicStatement` of `KPMoyPrasadLieLatticeStatements` (Kaletha–Prasad,
*Bruhat–Tits Theory: A New Approach* (2023), §13.3.1). Let `F` be a nonarchimedean local field
with maximal ideal `𝔪 = 𝓂[F]` of `𝒪[F]`, `G` an affine group over `F`,
`P : ParahoricBuildingData G` with the apartment axioms (`hP`) and
`h : P.MinimalCongruentCentralizerOrder`. For the models chosen in `KPMoyPrasadLieLattices` from
`hG`, `hZ`, `hU`:

1. `P.moyPrasadLie hG hP h x (r + 1) = 𝔪 • P.moyPrasadLie hG hP h x r` for every `x` and `r ≥ 0`
   (`ParahoricBuildingData.moyPrasadLie_add_one`), and
2. `(P.lieFiltrationData hZ hU hOrder hP).IsPeriodic`.

## Proof

**The shift (`moyPrasadLie_add_one`).** Fix a uniformizer `ϖ` and write `M = 𝒢_{x,r}`, a smooth
model (`moyPrasadModel_isSmooth`). Its first congruence model `M.congruenceModel ϖ 1` (the
dilatation of the unit section of the special fibre) is smooth
(`IntegralModel.dilatationStructure`). Its integral points over the integers of the maximal
unramified extension `K` are the first congruence subgroup of the base change of `M`
(`baseChangeUnramified_congruenceModel_integralPoints`); since the points of `M` over the
integers of `K` are `G(K)_{x,r}`, KP Proposition 8.5.16 over the integers of `K`
(`unramifiedMoyPrasadCongruence`) identifies this subgroup with `G(K)_{x,r+1}`, the points of
`𝒢_{x,r+1}` over the integers of `K` (`moyPrasadModel_unramifiedIntegralPoints`). Two smooth models
with the same points over the integers of `K` have the same Lie lattice
(`IntegralModel.lieLattice_eq_of_unramified`, KP Corollary 2.10.11), so
`𝔤_{x,r+1} = Lie(M.congruenceModel ϖ 1)`, and the Lie lattice of the first congruence model is
`𝔪 Lie(M)` (`IntegralModel.congruenceModelLieLattice`, KP Lemma A.5.13(4)).

**Periodicity.** `moyPrasadLieSpan` (module `KPMoyPrasadLieSpanProof`, KP 13.3.3) identifies
`lieFiltration x s` with `𝔤_{x,s}` for every `s`, so `IsPeriodic` is the shift above.

## Source

- Kaletha–Prasad, *Bruhat–Tits Theory: A New Approach* (2023),
  `kaletha-prasad-2023-bruhat-tits-new-approach`, SHA-256
  `05ad9a284a2577b34d1a270228b74dfb28f520561ae7772d8f38dddb78938732`: §13.3.1 (p. 470),
  Proposition 8.5.16 (p. 319), Corollary 2.10.11 (p. 124), Lemma A.5.13 (p. 636).
