# Change of transfer under change of auxiliary data

`Langlands.Endoscopy.Global.SetupChange` compares the transfer relations of two transfer setups
(`TransferSetup`, module `Langlands.Endoscopy.Global.TransferSetup`) of the same realized
endoscopic datum, central character and source levels whose auxiliary data are related by a
homomorphism `G̃'_C → G̃'_A` over `G'`. Strongly `G`-regular rows of the second setup go to rows of
the first. The image relation is preserved, and the general comparison of the module
`Langlands.Endoscopy.Global.TargetChange` then carries local and adelic matches from the first
setup to the second.

## Mathematical origin

Arthur's transfer (*A stable trace formula I*, §4, pp. 62–64) is defined with auxiliary data
$(\widetilde G',\widetilde\xi')$: a central extension $\widetilde G'\to G'$ by an induced torus
$\widetilde C'$ and an L-embedding $\widetilde\xi' : \mathcal G'\to {}^L\widetilde G'$. The transfer
factor $\Delta(\delta',\gamma)$ is a function of strongly $G$-regular $\delta'$ in $\widetilde G'$.
By (4.5),

$$\Delta(a_V z_V\delta_V,\gamma_V)=\chi_{a_V}(\delta'_V)\,\widetilde\eta'_V(z_V)\,\Delta(\delta_V,\gamma_V),$$

for $z_V\in\widetilde C'_V$ and a change $a_V\in H^1(W_{F_V},Z(\widehat{\widetilde G'}))$ of the
embedding. Here $\widetilde\eta'_V$ is the canonical character on $\widetilde C'_V$ and
$\chi_{a_V}$ is the character of $\widetilde G'_V$ attached to $a_V$. A homomorphism of auxiliary
data $\widetilde G'_C\to\widetilde G'_A$ over $G'$, with compatible L-embeddings, pulls the factors of
$A$ back to factors for $C$; Langlands and Shelstad treat this passage to a central extension
in *On the definition of transfer factors*, §4.4. Any two choices are dominated by a third,
as `DominationStatement` in the module `Langlands.Endoscopy.Global.AuxiliaryChange` states.
So these two operations describe how the transfer changes with the auxiliary data. On corresponding
strongly regular rows the factors, and the stable orbital integrals of corresponding test
functions, differ by a scalar.

In the Library the local factors of a transfer setup are data (`LocalLocus.Factors`) and are not
computed from the auxiliary data. This module therefore takes the factor relation of (4.5)
and the comparison of stable orbital integrals as explicit hypotheses, with an arbitrary scalar
`c`, and proves everything else.

## Maps of auxiliary data

* `Realization.Auxiliary.Map C A`, for `C A : R.Auxiliary`: a homomorphism
  `map : G̃'_C → G̃'_A` of the group schemes over `F`, with `map ≫ A.projection = C.projection`.
* `Map.localMap v : G̃'_{C,v} ⟶ G̃'_{A,v}`: the base change of `map` to `F_v`, transported
  along the identifications `localIso` of the local components with base changes.
  `Map.localMap_comp` shows it lies over `G'_v`.
* `Map.localPoints v : G̃'_C(F_v) →* G̃'_A(F_v)`, the map on points.
  `Map.localProjectionPoints_localPoints` shows it commutes with the projections to `G'(F_v)`.
  Hence `Map.overStronglyRegular_iff` and `Map.isImage_iff`: a point and its image lie over the
  same strongly `G`-regular points and are images of the same points of `G`.
* `QuasiSplitAuxiliary.Hom.toMap`: a morphism of quasi-split auxiliary data
  (`QuasiSplitAuxiliary.Hom`, module `AuxiliaryChange`) gives a map of the underlying auxiliary
  data (`QuasiSplitAuxiliary.toAuxiliary`, module `AuxiliaryForget`). By
  `Hom.toMap_localPoints`, its map on points is `Hom.localMap`.

## Strong regularity upstairs

`Realization.Auxiliary.OverStronglyRegular A v y` says that the projection of
`y ∈ G̃'(F_v)` to `G'(F_v)` is the image, under an admissible torus, of a strongly regular point
of `G`. This is the condition `TransferSetup.regular` (`TransferSetup.regular_iff`).

`Realization.Auxiliary.StronglyRegularStatement` states that such a point is strongly regular
in `G̃'_v`. This file states it and does not prove it. The argument is as follows. Let
$\delta'\in T'$ be the projection, with admissible isomorphism $T'\cong T$ and
$\gamma\in T$ strongly regular in $G$. The roots of $G'$ are among those of $G$, so
$\delta'$ is regular. The Weyl group of $(G',T')$ embeds in that of $(G,T)$, and no
nontrivial element of the latter fixes $\gamma$, so the centralizer of $\delta'$ in $G'$ is
$T'$. Its inverse image $\widetilde T'$ in $\widetilde G'$ is a maximal torus containing $y$. It is
the centralizer of $y$: the centralizer maps into $T'$, and $\widetilde T'$ is commutative. The rows of a transfer setup are indexed by strongly regular
points of `G̃'_v` (`LocalTestData.Index`), so the statement is what lets a map of auxiliary data
send rows to rows.

## Change of the transfer setup

Fix `T T' : TransferSetup R ζ`. `T'.withSource T.sourceLevels` is `T'` with the source levels
of `T`, so the two setups have literally the same source tests. Given `hs` (the statement above)
and `m : T'.aux.Map T.aux`:

* `rowMap hs m v`: the rows of `(T'.withSource T.sourceLevels).locus v` to the rows of
  `T.locus v`, given by `m.localPoints v` (`rowMap_point`).
* `image_rowMap_iff`: a row and its image match the same points of `G`.
* `pullbackFactors hs m v d c hc`: for factors `d` of `T` and nonvanishing scalars `c`, the
  factors `c q * d.Δ (rowMap q) p` of the second setup, which are again supported exactly on the
  image relation (`pullbackFactors_Δ`).
* `row_pullbackFactors`: with these factors, the row of the second setup at `q` is `c q` times
  the row of `T` at `rowMap q`, for arbitrary class representatives on both sides.
* `match_of_map`: at one place, assume the factors satisfy
  `d'.Δ q p = c q * d.Δ (rowMap q) p` and the stable orbital integrals satisfy
  `b'.orbital q g' = c q * b.orbital (rowMap q) g`. Then a match `g` of `f` for `T` gives the
  match `g'` of `f` for the second setup.
* `TransferData.pureAt_of_map` and `TransferData.pure_of_map`: for transfer data `E` of `T` and
  `E'` of the second setup with the same source data (`E'.ordinary = E.ordinary`), assume the
  two hypotheses at every place of a finite set `V` containing the exceptional places of `E'`.
  Then local matches of `f v` and `g v` for `T` at the places of `V` give
  `IsTransferAt E' V (pureAt V f) (pureAt V g')` and the adelic relation `IsTransfer E'` for the
  corresponding tests. This relation is the one of the module `AdelicTransfer`.
