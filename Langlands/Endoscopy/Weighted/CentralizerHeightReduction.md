# Reduction of the actual centralizer heights to three inputs

`CentralizerHeightStatement` (Waldspurger, *À propos du lemme fondamental
pondéré tordu*, Math. Ann. 343 (2009), §4.3, pp. 142–144) asserts that, for
twisted hyperspecial Levi data on \(G\), a point \(\eta\) with connected
centralizer \(D\), a model of \(D\) in good position, a Levi subgroup \(R\)
of \(D\) and compatible Levi tori \(A_{\tilde M}\) and \(A_R\), there are actual
height data for the centralizer descent. This file proves that it follows
from three statements about reductive groups over local fields.

## Result

- `centralizerHeightReduction : CentralizerHeightReductionStatement.{u, v, w, w'}`
  (the statement is in `Langlands.Endoscopy.Weighted.CentralizerHeightReductionStatement`):
  `CentralizerHeightStatement.{u, v, w, w'}` holds if
  - `hI : LeviCocharacterIwasawaStatement.{u}`: the Iwasawa decomposition
    \(G(F)=U_\nu(F)M(F)K\) and the integrality \(u\,x\in K\Rightarrow
    x\in K_M\) for a cocharacter \(\nu\) of a Levi subgroup \(M\) whose dynamic
    centralizer is \(M\), for reductive models of \(G\) and \(M\);
  - `hII : TorusCentralizerModelStatement.{u}`: for a reductive model
    \(\mathcal D\) of \(D\) and a maximal torus of \(D\) with a reductive model
    mapping to \(\mathcal D\), a subgroup \(R\) of \(D\) containing that torus
    which is the centralizer of a split torus has a reductive model mapping to
    \(\mathcal D\) whose integral points are \(R(F)\cap\mathcal D(\mathcal O)\);
  - `hN : SplitTorusRootNegationStatement.{u}`: the relative roots of a split
    torus in a connected reductive group are stable under negation.

## Proof

Take the data of `CentralizerHeightStatement`.

1. On \(G\): `G` is smooth and connected because `T.ambient` is a reductive
   model (`smooth_of_isReductive_model`,
   `connectedSpace_of_isReductive_model`). The height data `tw` are
   `LeviTorus.heightData` for `V'` with the models `T.ambient` and `T.levi`,
   the unit `U`, the morphism of models `T.inclusion`, the level `T.level`,
   the identity `T.ambient.integralPoints.comap (map m) = T.levi.integralPoints`
   (from `T.level` and `T.levelM`) and the twist `T.twist`. They use `hI`.
2. On \(D\): `exists_centralizerHeightData` (with `hI` and `hII`) gives height
   data `ce` with ambient model `C.model`, Levi map
   `rationalPoints.map (L.l ≫ L.p)`, identity automorphism, pairing realized
   by `V`, projection `V.project` and unipotent subgroups
   `Rr.chamberUnipotent V.f`.
3. Negation: `C.model` is a reductive model of `P.D`, so `P.D` is connected
   reductive (`isConnectedReductive_of_isReductive_model`), and `hN` applied
   to the split torus `A₀` (`Rr.split`) and `i₀` gives `hneg`.
4. Regularity: for a cocharacter of `V'.torus` with regular vector, its
   dynamic centralizer in `G` is represented by `m`
   (`LeviTorus.dynamicCentralizer_isRepresentedBy`).
5. Projection: after unfolding `TwistedHeightData.leviHeight`, the identity
   required by `CentralizerHeightData.project` is
   `LeviTorus.project_localHeight_eq_starProjection` for `V'`, `V`, `L.rM`,
   `g` and the hypotheses `_hg`, `_hκ`, `_horth` of the statement.
6. The witness is `centralizerHeightData` for these data, and
   `centralizerHeightData_isActual` shows that it is actual; the facts about
   `tw` hold by definition of `LeviTorus.heightData`, its pairing is realized
   by `LeviTorus.realizesPairing`.
