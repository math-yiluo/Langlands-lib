# A common pinned and cameral realization of the regular centralizer

`PinnedCameralStatement` combines the constructions of Ngô, *Le lemme
fondamental pour les algèbres de Lie*, Publ. Math. IHÉS **111** (2010),
§§1.1–1.4, 2.1–2.2 and 2.4. The same regular centralizer occurs in the
action on the Lie quotient and in the cameral description used for
endoscopy. Fixing the comparison with the universal stabilizer lets one
use both descriptions on the same regular Lie sections.

## Statement

Let $k$ be a field and $D$ a based root datum in good characteristic
(characteristic zero or greater than twice the Coxeter bound). The
statement asks for a split characteristic map $\chi$, a Kostant section
$\epsilon$ and a comparison $q$ from the pullback of its centralizer
to the universal stabilizer, satisfying the split extension condition.
All three choices precede the choice of a scheme over $k$ and an outer
torsor.

For every such base and torsor there must exist a twisted toral quotient
and a pinned form. For every realization of these two twists there must
exist `PinnedKostant` data. For each such choice $K$ there must exist
`K.pair.Centralizer` data $C$ for the same $q$, and for **every** such
$C$ a `K.CameralModel C`. This last condition adds the following to the
regular centralizer, gerbe and dilation data in `PinnedCentralizer`.

* A smooth affine fixed group $J^1$ and its open affine root subgroup
  $J'$ represent the respective families in auxiliary frames.
* There is an isomorphism $C.J\simeq J'$ unique with the split evaluation
  normalization `IsCameralEvaluation`.
* The regular semisimple open lies inside the regular locus. The root
  evaluation transported by the isomorphism satisfies `Evaluation.Regular`,
  giving the prescribed cameral torus charts.

The existence statement is defined here. The following consequences for
given models are proved in this module.

## The two descriptions and endoscopy

`CameralModel.data` takes the comparison $\chi^*J\to I$ directly from
$C$ and the evaluation directly from the root isomorphism. Thus
`data_comparison` is definitional, and the same comparison enters the
stabilizer identifications of Lemma 1.4.3 (p. 13) and the compatibility
with Lemma 1.9.2 (p. 19) in `CameralPinnedTransfer`.

`CameralModel.toFixed` is the composite $J\simeq J'\to J^1$ of
Propositions 2.4.2 and 2.4.7 (pp. 33, 36). The open immersion,
identification of relative identity components (Corollary 2.4.8, p. 37)
and isomorphism on regular semisimple parameters follow from
`CameralFixedInclusion`.

For a torsor datum and an associated endoscopic outer torsor, suppose
we have models on both sides and good characteristic for the ambient
datum. `TorsorDatum.exists_unique_transfer` combines `twistedTransfer`
with Proposition 2.5.1 (pp. 37–38). It gives a unique transfer of
invariant bases $\nu$, finite on underlying schemes, and a unique
homomorphism $\mu:\nu^*J\to J_H$ with the indicated square and regular
invertibility. The upper map on fixed groups is specified by restriction
in common frames. `IsTransfer.mu` uses transfer of the root evaluations.
`mu_toFixed` shows that the resulting square commutes on the entire
endoscopic base. Since $J_H\to J_H^1$ is an open immersion, cancellation
gives `mu_unique` from the square alone. `mu_isIso` applies after any
base change on which the ambient parameter is regular semisimple.
