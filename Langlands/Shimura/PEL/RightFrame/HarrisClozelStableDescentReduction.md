# Stable descent with the middle-degree occurrence from the automorphic transfer

The module `Langlands.Shimura.PEL.RightFrame.HarrisClozelStableDescentReduction` proves one
theorem, in the namespace `Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel.RightFrame`:

```text
clozelStableDescentOccurrence_of_automorphicTransfer_of_matsushima
  (hC : ClozelAutomorphicSimilitudeTransferStatement D C)
  (hM : CMHarrisMatsushimaOccurrenceStatement.{wS, wR} D C preservation … hRigid) :
  ClozelStableDescentOccurrenceStatement.{wS, wR} D C preservation … hRigid
```

It splits the statement `ClozelStableDescentOccurrenceStatement` (module
`Langlands.Shimura.PEL.RightFrame.HarrisClozelStableDescentStatement`) into an automorphic part,
Clozel's automorphic similitude transfer `ClozelAutomorphicSimilitudeTransferStatement` (module
`Langlands.Shimura.PEL.RightFrame.HarrisClozelAutomorphicTransferStatement`), and a cohomological
part, the Matsushima occurrence `CMHarrisMatsushimaOccurrenceStatement` (module
`Langlands.Shimura.PEL.HarrisCMMatsushimaOccurrenceStatement`). The theorem shows that these two
statements are interfaces from which the target follows, with nothing else to supply.

## Variables

The variables are those of `Langlands.Shimura.PEL.RightFrame.HarrisClozelStableDescentStatement`,
in the same order: the fields `E`, `F`, `L` with `τ₀`, the algebra `A` with `Module.Finite ℚ A`,
the datum `D : CentralSimpleUnitaryData E F A (r + 1)`, Harris's charts `C`, and the tower
parameters `preservation … hRigid` (universes `wS`, `wR`).

## Proof

1. Introduce the instance arguments and the hypotheses of the target up to `hb` (the datum, the
   place `v₀`, `S`, `P`, `w`, the regular weight and conjugate self-duality, the local
   components, `χ`, `b`); `dsimp only` removes the `letI`/`let` bindings of the target
   (`FiniteDimensional F A`, the division group `G`, the conjugate place `w̄`) by substituting
   them; then introduce `hCST`, `hG`, `T` and the four hypotheses on `T`.
2. Apply `hC` to the same arguments. Its conclusion gives `K`, `j`, `V`, `π_f`, `W`, `ρ`, `U`
   with `ht : RightFrame.IsClozelSimilitudeTransfer D C S.isoClass j π_f ρ U`, a nonzero vector `hfix`
   fixed by `(inverseOpposite U.obj).subgroup`, and
   `hcoh : IsCohomologicalAutomorphicFinitePart D C j π_f ρ r`.
3. The first component `ht.1` of `IsClozelSimilitudeTransfer` is the admissibility
   `Langlands.IsAdmissible π_f`. So `hM hD hn K j V π_f W ρ U ht.1 hfix hcoh` is
   `CMHarrisMiddleDegreeOccurs … ρ π_f U`, and `⟨K, …, U, ht, hM …⟩` is the conclusion of the
   target.

**Elaboration.** The hypotheses on `T` are written identically in the transfer statement and in
the target, but the two modules elaborate them with different auxiliary proof terms for
instance arguments (for example the proofs of `FiniteDimensional F A` and of the properties of the
division group). Checking that the arguments `T`, `hT`, … have the types `hC` expects at default
transparency unfolds the abbreviations around these terms (the adelic points of the division
group) and is expensive. The proof therefore first applies `hC` up to `hG`, and then applies the
result to `T` and its hypotheses under `with_unfolding_none`, where the types are matched without
unfolding definitions; the auxiliary proofs are identified by proof irrelevance.

## Scope

The theorem uses only the two hypotheses `hC` and `hM`; it proves neither of them. Each of them is
stated, not proved, in its module.
