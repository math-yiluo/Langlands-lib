# An integral maximal torus with a regular rational cocharacter

The module `Langlands.Endoscopy.Nonstandard.FullLeviTorus` proves
`Langlands.Endoscopy.Weighted.FullLevi.exists_integralTorus`. Let `G` be a
connected reductive group over a nonarchimedean local field `F` and `M` an
integral model of `G` over `𝒪[F]` whose special fibre is connected reductive
(a hyperspecial model). Then there is a closed relative torus
`j : T → M.group` over `𝒪[F]` such that

- the special fibre of `j` is a maximal torus of the special fibre of `M`;
- the generic fibre `M.genericTorusMap T j` is a maximal torus of `G`;
- the generic fibre of `T` has a cocharacter `ν` over `F` that pairs nonzero
  with every root of every root datum of this torus over the separable
  closure of `F`.

This is the familiar fact from the Bruhat–Tits theory of hyperspecial models
that such a model contains a maximal torus over `𝒪[F]` containing a maximal
split torus, and that the centralizer of the generic maximal split torus is
this maximal torus, so a regular cocharacter of the split part is regular
for the whole torus. It supplies the integral torus of the local Levi datum
in `Langlands.Endoscopy.Nonstandard.FullLeviLocal`.

## Proof

1. `exists_maximalSplitTorus_of_reductive_localField` gives a maximal split
   torus `S → M.group` over `𝒪[F]`, and the model is reductive
   (`IntegralModel.isReductive_of_reductive_localField`).
2. Since `𝒪[F]` is Henselian, `HenselianTorusLifting.containingMaximalData`
   gives a closed relative torus `T₀` of the model containing `S`, whose
   special fibre is a maximal torus.
3. `UnramifiedTorusSplitting.exists_finiteUnramified_isSplitTorus` gives a
   finite unramified Galois extension `E'` of `F` over whose integers `T₀`
   splits. After base change to these integers the torus is fibrewise maximal
   (`isFibrewiseMaximalTorus_baseChange_of_residue`), so its generic fibre is
   a maximal torus over `E'` (`isMaximalTorus_genericSplitTorusHom`,
   transported by `genericSplitTorusHom_baseChange`), and hence the generic
   fibre `j` of `T₀` is a maximal torus of `G` (`IsMaximalTorus.of_baseChange`).
4. `G` is quasi-split, by `henselianFiniteResidueQuasiSplit` applied to the
   reductive model. So the maximal torus `j`, which contains the maximal split
   torus `S_F`, represents the centralizer of `S_F`
   (`quasiSplitMaximalTorusCentralizer`). This gives torus centralizer data,
   whose regular cocharacter (`TorusCentralizerTorusData.regularCocharacter`)
   stays regular over the separable closure
   (`regularCocharacter_baseChange_isRegular`); a regular cocharacter pairs
   nonzero with every root (`IsRootDatumOf.root'_ne_zero_of_isRegularCocharacter`).

The file declares local instances for the normed field structure of `F`
and for valuation extensions to algebraic extensions, which the cited
results need.
