# Existence of Kaletha's isomorphism `ι` for tori (Theorem 4.8)

Source: T. Kaletha, *Rigid inner forms of real and p-adic groups*, Ann. of Math. 184 (2016)
(source id `kaletha-rigid-inner-forms-2016`), Theorem 4.8 and its proof in §4.6.

The module proves `Langlands.Endoscopy.Rigid.TorusIsomorphismExistenceStatement`
(`Langlands.Endoscopy.Rigid.TateNakayamaStatement`): for a field `F` with separable closure `K`,
a local invariant `inv` (`IsLocalInvariant F K inv`) and a canonical `u`-extension `W`
(`W.IsCanonical inv`), there is a family `ι : TorusFamily W` of bijections
`Ȳ_{+,tor}(Z → S) ≃ H¹(u → W, Z → S)` satisfying `IsKalethaTorusFamily inv W ι`.

## Declarations

- `exists_isKalethaTorusFamily hinv hW`: the statement for fixed `F`, `K`, `inv`, `W`.
- `torusIsomorphismExistence : TorusIsomorphismExistenceStatement`: the statement for all
  `F`, `K`, `inv`, `W`, from `exists_isKalethaTorusFamily`.

## Proof

1. `F` has characteristic zero (`charZero_of_isLocalInvariant`), and the canonical extension
   has a section datum `D` with the canonical class
   (`UExtension.IsCanonical.exists_sectionDatum`, `Langlands.Endoscopy.Rigid.TorusLevelSplitting`).
2. Every level `j` has a locally constant level splitting for `D`: take a fundamental cocycle at
   `j` (`exists_isFundamentalCocycle`,
   `Langlands.Endoscopy.Rigid.TorusTateNakayama.FundamentalCocycle`) and apply
   `exists_isLevelSplitting_of_isFundamentalCocycle`. This is the hypothesis `hspl` of
   `iotaMap` (`Langlands.Endoscopy.Rigid.TorusIotaMap`).
3. For each valid object `X`, `ι X hX` is `Equiv.ofBijective (iotaMap D hspl X hX)`. Injectivity
   is `iotaMap_injective` (`Langlands.Endoscopy.Rigid.TorusIotaInjective`) and surjectivity is
   `iotaMap_surjective` (`Langlands.Endoscopy.Rigid.TorusIotaSurjective`). Their hypotheses on
   the tori `X.S` and `X.Sbar` (`IsTorus`, from `X.IsValid K`) are the two results of
   `Langlands.Endoscopy.Rigid.TorusTateNakayama.LevelHoms`:
   `exists_eq_zsmul_of_cocharacterEval_eq_one` (a cocharacter trivial on `μ_n` lies in `nY`)
   and `exists_cocharacter_of_levelU` (an equivariant homomorphism `u_{E/F,n}(K) → S(K)` is
   given on the diagonal by a cocharacter `λ` with `∑_b b λ = n ν`).
4. The four fields of `IsKalethaTorusFamily` are `iotaMap_add`, `iotaMap_natural`,
   `iotaMap_tateNakayama` and `iotaMap_lifts` (`Langlands.Endoscopy.Rigid.TorusIotaProperties`):
   each theorem is the field with `iotaMap D hspl X hX` in place of `ι X hX`, and
   `Equiv.ofBijective` does not change the function.
