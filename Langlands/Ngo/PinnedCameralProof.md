# Proof of the pinned cameral realization

This module proves `Langlands.Ngo.PinnedCameralStatement` from
`Langlands.Ngo.PinnedCameral`: the theorem `Langlands.Ngo.pinnedCameral`.
The mathematics is that of Ngô, *Le lemme fondamental pour les algèbres de
Lie*, Publ. Math. IHÉS **111** (2010), §§2.1 and 2.4: the regular
centralizer $J$ of §2.1, the fixed group $J^1$ (Lemma 2.4.1, p. 33), the
open subgroup $J'$ of Definition 2.4.5 (p. 35), and the comparison
$J\simeq J'$ of Propositions 2.4.2 and 2.4.7 (pp. 33, 36), described in
auxiliary frames as in Lemma 2.4.4 (p. 35).

## The model for a given centralizer

`PinnedKostant.cameralModel` builds a `K.CameralModel C` for every pinned
Kostant pair `K` and every `C : K.pair.Centralizer q`, in good
characteristic for the based datum `D`, from two hypotheses:
`TwistedRegularOrbitStatement` and `CameralTwistedComparisonStatement`.

* The fixed group is a model chosen with `cameralTwistedFixed`, for the
  root datum `D.datum` with its base `D.base` and the given toral twist
  `A`. The root subgroup is a model of the root condition in it, chosen
  with `cameralTwistedRoot`.
* `CameralTwistedComparisonStatement` is applied to the descended Kostant
  pair `K.pair`, with good characteristic for the split pinning
  (`goodCharacteristic_split_iff`). Its compatibility hypothesis between
  the pinned outer action and the action on the based root datum holds on
  weights because the outer action on the split datum is defined by
  transport along `splitDatumEquiv`. This is the computation already used
  by `PinnedKostant.cameralOfComparison`. The statement gives a unique
  isomorphism from the Kostant centralizer to the root subgroup whose
  transported evaluation satisfies `IsCameralEvaluation`. The group
  `C.J` is this centralizer with its commutativity, so the isomorphism
  is the field `iso`, the existence part gives `normalized` and the
  uniqueness part gives `unique`.
* The inclusion of the regular semisimple open in the regular open is
  `KostantPair.regularSemisimple_le_regular`, which uses
  `TwistedRegularOrbitStatement`.
* The transported root evaluation is a root evaluation
  (`TwistedRoot.evaluation_isRoot`). The second case of
  `cameralRegularEvaluation` then gives its cameral torus charts,
  the field `charts`.

## The statement

`pinnedCameral_of` derives `PinnedCameralStatement` from
`PinnedCentralizerStatement` and the two statements above. For a field `k`
and a based datum `D` in good characteristic, the characteristic map
$\chi$, the Kostant section $\epsilon$ and the comparison $q$ come from
`PinnedCentralizerStatement`, together with the existence of toral
twists, pinned forms, pinned Kostant pairs and centralizers for every
base and outer torsor. The remaining clause asks for a cameral model for
**every** centralizer `C`; `PinnedKostant.cameralModel` gives one. Its
construction uses no field of `C`, since the group `C.J` is in every
case the stabilizer of the descended Kostant section.

`pinnedCameral` applies `pinnedCameral_of` to the theorems
`pinnedCentralizer`, `twistedRegularOrbit` and `cameralTwistedComparison`.
The module ends with an axiom check of `pinnedCameral`, which uses only
`propext`, `Classical.choice` and `Quot.sound`.
