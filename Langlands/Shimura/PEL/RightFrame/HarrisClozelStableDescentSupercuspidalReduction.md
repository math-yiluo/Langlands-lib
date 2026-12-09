# Supercuspidal stable descent from automorphic transfer and Matsushima occurrence

The module `Langlands.Shimura.PEL.RightFrame.HarrisClozelStableDescentSupercuspidalReduction`
defines `ClozelStableDescentOccurrenceSupercuspidalReductionStatement` in
`Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel.RightFrame` as the implication below.

```text
ClozelAutomorphicSimilitudeTransferSupercuspidalStatement D C →
  CMHarrisMatsushimaOccurrenceStatement.{wS, wR} D C preservation … hRigid →
  ClozelStableDescentOccurrenceSupercuspidalStatement.{wS, wR} D C preservation … hRigid
```

The theorem `clozelStableDescentOccurrenceSupercuspidal_of_automorphicTransfer_of_matsushima`
proves this implication using the composition in
`clozelStableDescentOccurrence_of_automorphicTransfer_of_matsushima`. The
supercuspidal hypothesis on the component of `P` at the divided place `w` is passed to the
transfer together with the irreducibility and admissibility hypotheses at all finite places.
[Stable descent reduction](HarrisClozelStableDescentReduction.md)

## Proof

1. Introduce the transfer and occurrence premises `hC` and `hM`, then the descent data
   through the band inner product hypothesis `hb`.
   Simplify the local bindings for `FiniteDimensional F A`, the division group, and
   the conjugate place. Introduce the remaining arguments, including the summand `T`
   and its irreducibility, transfer, and involution stability hypotheses.
2. Apply `hC` through the connected reductive hypothesis `hG`, supplying
   `hsuper : (P.localComponent w).IsSupercuspidal` immediately after `hloc`.
   Apply the resulting function to `T` and its hypotheses using `with_unfolding_none`.
   This matches the auxiliary proofs in the instance arguments by proof irrelevance
   without unfolding the definitions of the adelic points.
3. The transfer returns `K`, its complex embedding `j`, the finite adelic
   representation `πf`, the algebraic coefficient representation `ρ` and the small level
   `U`, with `ht : IsClozelSimilitudeTransfer D C S.isoClass j πf ρ U`. It also
   supplies the nonzero fixed vector at `(inverseOpposite U.obj).subgroup` and
   cohomological realization in degree `r`. The first component of `ht` gives
   admissibility of `πf`. Apply `hM` to that admissibility, the fixed vector and the
   cohomological realization to obtain `CMHarrisMiddleDegreeOccurs` for the same
   `ρ`, `πf` and `U`. Return these witnesses with `ht` and the occurrence.

[Supercuspidal automorphic transfer](HarrisClozelAutomorphicTransferSupercuspidalStatement.md)
and [Matsushima occurrence](../HarrisCMMatsushimaOccurrenceStatement.md) specify the two inputs.
