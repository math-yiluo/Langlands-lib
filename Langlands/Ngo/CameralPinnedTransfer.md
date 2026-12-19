# Endoscopic transfer on stabilizers of Lie sections

Ngô, *Le lemme fondamental pour les algèbres de Lie*, Publ. Math. IHÉS
**111** (2010), identifies the stabilizer of a regular semisimple section
with its cameral torus in Lemma 1.4.3 (p. 13), compares the two cameral
tori in Lemma 1.9.2 (p. 19), and constructs the endoscopic morphism of
regular centralizers in Proposition 2.5.1 (pp. 37–38). This module combines
the three constructions for pinned forms and proves that they commute.

## Fixed choices

`PinnedKostant.CameralData` uses the outer action transported by the
equivalence from the split pinning to the given based root datum. It
includes a morphism $\chi^*J\to I$ extending the regular comparison
and an evaluation identifying $J$ with the cameral root functor, with
the split normalization. Here $J$ is the stabilizer of the twisted
Kostant section.

`PinnedKostant.cameralOfComparison` constructs such data from a specified
comparison satisfying `IsSectionExtension`. It assumes good characteristic
and the statements `TwistedRegularOrbitStatement`,
`CameralTwistedFixedStatement` and `CameralTwistedComparisonStatement`.
It transports the characteristic bound and the action on characters
across `splitDatumEquiv`, then uses `cameralTwistedRoot` and
`KostantPair.cameralDataOfComparison`. The projection to the original
comparison is a definitional equality.

## Transfer

Given an endoscopic reduction, a transfer $\nu$ of the invariant bases,
good characteristic for the ambient datum and the above cameral data
for both pinned forms, `TorsorDatum.IsTransfer.onKostant` applies
`cameralTwistedTransfer` to their root evaluations. This yields the
unique normalized homomorphism $\nu^*J\to J_H$ over the full endoscopic
base. It is an isomorphism after any base change landing over the
ambient regular semisimple open.

Let $x$ and $x_H$ be Lie sections on a test scheme with characteristics
$\nu c$ and $c$ respectively, where $\nu c$ is regular semisimple.
Write $t_x:J_{\nu c}\simeq I_x$ and $t_{x_H}:J_{H,c}\simeq I_{x_H}$
for transport using the two comparison morphisms. `stabilizerIso` is
the composite
$$
  I_x \xrightarrow{t_x^{-1}} J_{\nu c}
       \xrightarrow{\mu_c} J_{H,c} \xrightarrow{t_{x_H}} I_{x_H}.
$$
The endoscopic regularity needed here follows by pulling back the
inclusion of regular opens. No conjugator between the sections is used.

`stabilizerIso_comm` cancels the inverse transports in the square with
the two cameral tori. By uniqueness on the tori, `stabilizerIso_eq`
recovers the same composite from any torus comparison with the common
frame evaluation formula. `MatchesStabilizers` asks for this formula
after transport to every pair of cameral torus models.
`existsUnique_stabilizerIso` proves existence by the square and the
transfer formula. For uniqueness it constructs models using `cameralTorus`
for the two Weyl actions, applies `stabilizerIso_eq` to the induced
comparison, and cancels the identifications with these models.
