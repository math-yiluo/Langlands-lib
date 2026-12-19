# Actual heights on the simply connected Levi cover from integral models

Module `Langlands.Endoscopy.Weighted.CoverHeightReduction`. It proves
`Langlands.Endoscopy.Weighted.CoverHeightReductionStatement` (module
`Langlands.Endoscopy.Weighted.CoverHeightReductionStatement`): the statement
`Langlands.Endoscopy.Weighted.CoverHeightStatement` (module
`Langlands.Endoscopy.Weighted.SimplyConnectedLevi`) follows from two statements about integral
models:

- `Langlands.GroupScheme.CoverLeviModelStatement` (module
  `Langlands.GroupScheme.IntegralModel.CoverLeviModel`): reductive models of the preimages
  `L_sc ⊇ R_sc` in the simply connected cover, whose integral points are the preimage of
  `𝒟(𝒪)` and its intersection with `R_sc(F)`;
- `Langlands.GroupScheme.LeviCocharacterIwasawaStatement` (module
  `Langlands.GroupScheme.IntegralModel.LeviCocharacterIwasawa`): the Iwasawa decomposition
  and its integrality along a central cocharacter of a Levi subgroup.

## `coverHeightReduction`

`coverHeightReduction : CoverHeightReductionStatement.{u, v, w, w'}`, that is, from
`hM : CoverLeviModelStatement.{u}` and `hI : LeviCocharacterIwasawaStatement.{u}` it derives
`CoverHeightStatement.{u, v, w, w'}`.

This is the passage in Waldspurger, *À propos du lemme fondamental pondéré tordu*, Math. Ann.
343 (2009), §4.4, pp. 144 and 147. There the weights `v^{L_sc}_{R_sc}` are built from the
Iwasawa heights of `L_sc(F)` with respect to the preimage `K_{L_sc}` of `K_L = K_η ∩ L(F)`.

Proof. Fix the data of `CoverHeightStatement`: the centralizer model `C`, the Levi subgroup
`L`, the face Levi `FLv`, the cover `CL`, its arrangement `CA` and the unit `Us`.

1. *Hypotheses of `CoverLeviModelStatement`.* Use `D = P.D` with the model `C.model`, the
   maximal torus `C.t` (`C.maximal.1`) with its model `C.torusModel` and `C.torusIntegral`, and
   the cover `CL.d`, `CL.π`.
   - The torus lies in `FLv.group` through `L.tR ≫ FLv.rL`, by `FLv.inLevi` and `L.torus`.
   - `FLv.group` is the centralizer of the split torus `𝔾_m` (`isSplitTorus_gm`) through the
     cocharacter `groupHom FLv.ν ≫ V.fM ≫ FLv.rL`. Its composite with `FLv.incl` is
     `groupHom (FLv.ν ≫ V.f) ≫ i₀` (by `FLv.inLevi` and `V.inLevi`). For `𝔾_m` the torus
     centralizer is the dynamic centralizer (`torusCentralizer_gm_eq_dynamicCentralizer`), so
     this is `FLv.represents`.
   - `L.R` is the centralizer of the split torus `V.torus` through `V.fM`. This is
     `V.centralizer`, rewritten with `FLv.inLevi` and `V.inLevi`.
   - The preimages are `CL.preimage` and `CL.preimageR`, the latter rewritten with
     `FLv.inLevi`.

   This gives reductive models `ℒ` of `CL.levi` and `ℛ` of `CL.small`, a model morphism
   `ℛ ⟶ ℒ` extending `CL.rIncl`, and the two equalities of integral points.
2. *Level.* `Us.K = ℒ.integralPoints`. Unfold `Us.K` through `_hKs`, `_hKL` and `_hK` to the
   preimage of `C.model.integralPoints` under `πL` followed by `FLv.incl`. By `CL.comm` this
   is the preimage under `CL.incl ≫ CL.π ≫ CL.d`, which is `ℒ.integralPoints`.
3. *Regularity of `L_sc`.* `CL.levi` is smooth (`smooth_of_isReductive_model`, module
   `Langlands.GroupScheme.IntegralModel.ReductiveModelFibre`) and connected
   (`connectedSpace_of_isReductive_model`, module
   `Langlands.Endoscopy.Weighted.LeviTorusHeight`), because it has the reductive model `ℒ`. Both
   `CL.levi` and `CL.small` are affine (`isAffine_of_isAffineHom`).
4. *Twist.* Since `Us.origin = 1`, the automorphism `ad Us.origin` of the untwisted space
   `TwistedSpace.ofAut (MulEquiv.refl _)` is the identity. Unfolding `ad` through `chart` and
   `rightChart`, this is `1 * y = y * 1`.
5. *Height data.* `LeviTorus.heightData` (module `Langlands.Endoscopy.Weighted.LeviTorusHeight`)
   applied to the Levi torus `CA.Vs`, with `hI`, `Us`, `ℒ`, `ℛ` and the facts above, gives
   `TwistedHeightData` on `L_sc` with Levi `R_sc`. Its fields `embedM = rationalPoints.map
   CL.rIncl` and `θ = MulEquiv.refl _` hold by definition. The pairing is realized
   (`LeviTorus.realizesPairing`) and the unipotent subgroups are the `chamberUnipotent` ones
   (`RootRealization.realizesUnipotent_chamberUnipotent`). So the data are actual
   (`CoverArrangement.IsActual`).
