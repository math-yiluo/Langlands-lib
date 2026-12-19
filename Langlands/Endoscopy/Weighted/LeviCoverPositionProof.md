# Proof of `LeviCoverPositionReductionStatement`

The theorem `leviCoverPositionReduction` proves
`LeviCoverPositionReductionStatement` (module
`Langlands.Endoscopy.Weighted.LeviCoverPosition`): the reductive models of
the preimages of Levi subgroups in the simply connected cover
(`CoverLeviModelStatement`) imply `LeviCoverPositionStatement`. The good
position and the Iwasawa decomposition are those that J.-L. Waldspurger,
*À propos du lemme fondamental pondéré tordu*, Math. Ann. 343 (2009), §4.4,
p. 146, uses for \(L_{sc}\).

The Iwasawa decomposition along a central cocharacter of a Levi subgroup is
the theorem `Langlands.GroupScheme.leviCocharacterIwasawa` (module
`Langlands.GroupScheme.IntegralModel.LeviCocharacterIwasawaUnramified`), which
proves `LeviCocharacterIwasawaStatement`.

It uses the helper modules
`Langlands.GroupScheme.SimplyConnected.CoverDynamicLift` and
`Langlands.Endoscopy.Weighted.LeviCoverCocharacters`.

## Proof

Fix the data of `LeviCoverPositionStatement`: `C : CentralizerModel P`,
`L : CentralizerLevi C`, `A : CentralizerArrangement L`, a face `Q` with face
Levi subgroup `FLv` (\(L_Q\)), `Cv : CentralizerCover L` and
`FC : FaceCover Cv FLv` (\(L_{sc}\)).

1. **Models.** Apply `CoverLeviModelStatement` with
   - the reductive model `C.model` of \(D\) and the maximal torus `C.t`
     (maximal by `C.maximal`) with its reductive model `C.torusModel` and the
     model morphism `C.torusIntegral`;
   - the simply connected cover `Cv.πD`, `Cv.d` (`Cv.isCover`);
   - \(L\) = \(L_Q\) through `FLv.incl`, containing the torus through
     `L.tR ≫ FLv.rL`, and centralizer of the split torus
     \(\mathbb G_m\) (`isSplitTorus_gm`) through the cocharacter
     `groupHom FLv.ν ≫ A.V.fM ≫ FLv.rL`. The torus centralizer of a cocharacter
     is its dynamic centralizer (`torusCentralizer_gm_eq_dynamicCentralizer`),
     and `FLv.represents` represents it;
   - \(R\) through `FLv.rL`, centralizer of the split torus \(A_R\)
     (`A.V.split`) through `A.V.fM`; here `FLv.inLevi`, `A.V.inLevi` and
     `A.V.centralizer` apply;
   - \(L_{sc}\) through `FC.incl`: the preimage of the range of `FLv.incl`,
     which is the centralizer in `FLv.represents`, is represented by
     `FC.incl` (`FC.represents`);
   - \(R_{sc}\) through `FC.rS`: `FC.rS ≫ FC.incl = Cv.iR` (`FC.inLevi`)
     represents the preimage of \(R\) (`Cv.representsR`).

   This gives reductive models \(\mathcal L\) of \(L_{sc}\) and \(\mathcal R\)
   of \(R_{sc}\), a model morphism \(\mathcal R\to\mathcal L\) extending
   `FC.rS`, and the equalities of integral points. Since
   \(K_{SC}\) = `Cv.model.integralPoints` is the preimage of \(K_\eta\) under
   `Cv.πD ≫ Cv.d` (`Cv.level`), \(\mathcal L(\mathcal O)\) is the preimage of
   \(K_{SC}\) under `FC.incl`. Then \(\mathcal R(\mathcal O)\) is the preimage
   of \(K_{SC}\) under `FC.rS ≫ FC.incl = Cv.iR`. These are the first two
   parts of the conclusion.

2. **Iwasawa decomposition.** Let \(\nu'\) be a cocharacter of \(A_R\) regular
   for `leviRoots A.R Q`, and \(g\in L_{sc}(F)\).
   `FaceCover.exists_cocharacter` (module
   `Langlands.Endoscopy.Weighted.LeviCoverCocharacters`) gives a cocharacter
   `νs` of \(R_{sc}\) whose centralizer in \(L_{sc}\) is represented by
   `FC.rS`, and whose dynamic unipotent subgroup in \(L_{sc}\) is mapped by
   `FC.π` into the dynamic unipotent subgroup of
   `groupHom ν' ≫ A.V.fM ≫ FLv.rL` in \(L_Q\).
   `leviCocharacterIwasawa`, applied to \(\mathcal L\),
   \(\mathcal R\), `FC.rS` and `νs`, writes \(g=u\,\mathrm{rS}(x)\,k\) with
   \(u\) in the dynamic unipotent subgroup of `νs ≫ FC.rS`, \(x\in R_{sc}(F)\)
   and \(k\in\mathcal L(\mathcal O)\). Then \(\pi(u)\) lies in
   \(U_{L_Q}(\nu')(F)\), and the image of \(k\) under `FC.incl` lies in
   \(K_{SC}\) by step 1.
