# Actual Iwasawa heights on the simply connected Levi cover

Module `Langlands.Endoscopy.Weighted.CoverHeightProof`.

`Langlands.Endoscopy.Weighted.coverHeight : CoverHeightStatement.{u, v, w, w'}` proves the
statement of [`SimplyConnectedLevi`](SimplyConnectedLevi.md) with no additional hypotheses.

In Waldspurger, *À propos du lemme fondamental pondéré tordu*, Math. Ann. 343 (2009), §4.4,
p. 144, `L_sc ⊇ R_sc` are the preimages of `L_Q ⊇ R` in the simply connected cover of the
derived group of `D`. Let `K_η` be the integral points of the model of `D`, let
`K_L = K_η ∩ L_Q(F)` and let `K_{L_sc}` be the preimage of `K_L` in `L_sc(F)`. For every
Euclidean realization of the cover (`CoverArrangement`, p. 146), there are actual height data
on `L_sc` with Levi subgroup `R_sc` and compact subgroup `K_{L_sc}`. These are the heights used
for the weight `v^{L_sc}_{R_sc}` on p. 147.

## Proof

[`coverHeightReduction`](CoverHeightReduction.md) takes two inputs at universe `u`, the
universe of the field:

1. `CoverLeviModelStatement` gives reductive models `ℛ ⟶ ℒ` of `R_sc ⊆ L_sc` with integral
   points `K_{L_sc} ∩ R_sc(F)` and `K_{L_sc}`, respectively.
   [`coverLeviModelReduction`](../../GroupScheme/IntegralModel/CoverLeviModelReduction.md)
   obtains these models from two theorems:
   - [`simplyConnectedCoverModel`](../../GroupScheme/IntegralModel/SimplyConnectedCoverModelProof.md)
     gives a reductive model of the simply connected cover of the derived group, with integral
     points the preimage of the ambient integral points, and a maximal torus of the cover with
     a torus model mapping to the cover model (Conrad, *Reductive group schemes*, 2014,
     Exercise 6.5.2).
   - [`torusCentralizerTorusModel`](../../GroupScheme/IntegralModel/TorusCentralizerTorusModelProof.md)
     gives a reductive model of the centralizer of a split torus, with the induced integral
     points and a morphism from the given maximal torus model.
2. [`leviCocharacterIwasawa`](../../GroupScheme/IntegralModel/LeviCocharacterIwasawaUnramified.md)
   proves `LeviCocharacterIwasawaStatement`, the Iwasawa decomposition and its integrality
   along a central cocharacter of a Levi subgroup.

The reduction identifies `K_{L_sc}` with the integral points of `ℒ` and builds the height data
with [`LeviTorus.heightData`](LeviTorusHeight.md). The proof term is

```lean
coverHeightReduction
  (GroupScheme.coverLeviModelReduction GroupScheme.simplyConnectedCoverModel
    GroupScheme.IntegralModel.torusCentralizerTorusModel)
  GroupScheme.leviCocharacterIwasawa
```

The theorem depends only on `propext`, `Classical.choice` and `Quot.sound`.
