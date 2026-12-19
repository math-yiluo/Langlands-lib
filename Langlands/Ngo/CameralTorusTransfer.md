# Endoscopic transfer between the two cameral tori

Ngô, *Le lemme fondamental pour les algèbres de Lie*, Publ. Math. IHÉS
**111** (2010), Lemma 1.9.2, p. 19, compares the tori of (1.4.2) at an
endoscopic parameter $c$ and its image $\nu c$ in the ambient regular
semisimple open. We use the restriction of cameral families in the proof
of Proposition 2.5.1, pp. 37–38, to obtain this comparison. This also
identifies the map induced by any compatible transfer on regular centralizers.

## Normalization

Fix a common torsor giving a framed transfer `l`, a test scheme $Z$ over
the base, a parameter $c$ on $Z$, and realizations `L`, `L'` of the two
cameral tori. `Cameral.MatchesTori` means that on every further test over
$Z$, in every common frame $p$ for $c$, one has
$$
  \operatorname{ev}_{p}(m(y)) =
  \operatorname{ev}_{\operatorname{transfer}(p)}(y)
$$
as points of the split torus. The transfer of the frame uses the given
Weyl correction. `Frame.toLift` forgets the frame but keeps its toral
lift. The original outer frame is recovered using its outer label.

For a regular endoscopic parameter the formula determines the morphism
uniquely under the good characteristic hypothesis for the endoscopic
datum. Indeed we can first choose a common label étale locally and then
choose a toral lift using the torsor of pairs. Evaluation on the target
torus is injective in such a frame. Twice applying descent for equality
of morphisms proves `MatchesTori.unique`.

## Construction and scope

`Cameral.HasTransfer.torusIso` takes a transfer between two group schemes
with regular evaluation, and regularity on both sides. It identifies the
source torus with the pullback of the ambient group, applies the transfer
at $c$, and identifies the target pullback with the endoscopic torus.
`torusIso_matches` uses naturality and the composition isomorphism for
base change on points to reduce the formula to that for the given
transfer. Thus `torusIso_unique` also gives independence of the chosen
group models and evaluation isomorphisms.

`IsFramedTransfer.preimage_regular` proves
$\nu^{-1}(\mathfrak c^{\mathrm{rs}})\subseteq \mathfrak c_H^{\mathrm{rs}}$.
On a cover trivializing the common torsor, the chart equation reduces
this to the split case. There `toralTransferFinite` factors the pulled
back discriminant as the endoscopic discriminant times a signed square,
so the basic opens have the asserted inclusion.

`IsFramedTransfer.existsUnique_torusIso` uses only ambient regularity
of the parameter, good characteristic for both data, and the explicit
hypotheses `CameralTwistedFixedStatement` for the two groups and
`CameralTwistedTransferStatement`. It uses the fixed group models and
`cameralRegularEvaluation`. `TorsorDatum.IsTransfer.existsUnique_torusIso`
specializes to an endoscopic reduction, for which the ambient characteristic
bound implies the endoscopic one. The torus realizations and transfer of
the bases are inputs. The fixed group and transfer statements are
hypotheses of this deduction of Lemma 1.9.2.
