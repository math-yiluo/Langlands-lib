# The regular unit identity for similitude groups in the field case

Notation as in `Langlands.BaseChange.Unitary.SimilitudeFieldCorrespondence`: \(D\) an
`UnramifiedSimilitudeDatum F n` with base similitudes \(G_F\) (`D.base.G`), extended similitudes
\(G_L\) (`D.upper.G`), twisting automorphism \(\theta\) (`D.action`) and hyperspecial units
\(K_F\) = `D.base.K.subgroup`, \(K_L\) = `D.upper.K.subgroup`. The coefficient algebra
`D.base.M` is assumed to be a field.

The statement `RegularStableMatching D D.base.sphericalUnit D.upper.sphericalUnit`
(`Langlands.BaseChange.Unitary.SimilitudeRegularFundamentalLemma`) is the regular case of the
fundamental lemma for the units \(\mathbf 1_{K_F}\), \(\mathbf 1_{K_L}\) of the spherical Hecke
algebras (R. E. Kottwitz, *Base change for unit elements of Hecke algebras*, Compositio Math. 60
(1986), §4, printed pp. 249–250; J. Arthur and L. Clozel, *Simple algebras, base change, and the
advanced theory of the trace formula*, Ch. I, §5, pp. 48–49): for every regular semisimple
\(\gamma\in G_F\),
\[
\sum_{x}\int_{G_x\backslash G_F}\mathbf 1_{K_F}(g^{-1}xg)\,dg
=\sum_{\delta}\int_{G_{\delta\theta}\backslash G_L}\mathbf 1_{K_L}(h^{-1}\delta\,\theta(h))\,dh ,
\]
where \(x\) runs over representatives of the conjugacy classes stably conjugate to \(\gamma\),
\(\delta\) over representatives of the \(\theta\)-twisted classes of norm \(\gamma\), and the
quotient measures are compatible with the normalized Haar measures and with one Haar measure on
the centralizer of \(\gamma\). This file assembles that identity in the field case from finite
representative families for the two families of classes, following the proof of the unitary
case in `Langlands.BaseChange.Unitary.RegularUnitFundamentalLemma`.

## Statements

- `SimilitudeModel.coe_centralizerIdEquiv C x z`: the identification of the centralizer of
  \(x\) in a similitude group with its twisted centralizer for the identity twist is the identity
  on underlying elements.
- `UnramifiedSimilitudeDatum.regularUnitMatching_of_field D hC hReps`: if `D.base.M` is a field
  (`hC`) and, for every regular semisimple \(\gamma\in G_F\), the stable class of \(\gamma\) has a
  finite family of conjugacy class representatives and the set of \(\delta\in G_L\) of norm
  \(\gamma\) has a finite family of \(\theta\)-twisted class representatives (`hReps`, as
  `ConjugacyRepresentatives`), then
  `RegularStableMatching D D.base.sphericalUnit D.upper.sphericalUnit` holds.

## Proof

Fix \(\gamma\), representative families \(r_F\), \(r_L\), a Haar measure \(\mu\) on the
centralizer of \(\gamma\) and conjugating matrices. The orbital measure data with the required
centralizer measures exist by `exists_regularOrbitalMeasures`
(`Langlands.BaseChange.Unitary.SimilitudeRegularOrbitalMeasures`). For given such data:

- Every base representative is regular semisimple, being stably conjugate to \(\gamma\), so its
  unit orbital integral is integrable by `SimilitudeModel.integrable_regularUnit`
  (`Langlands.BaseChange.Unitary.SimilitudeRegularUnitIntegrability`).
- A representative whose twisted centralizer has no fixed coset in the level contributes the
  zero orbit function (`unitVanishing_of_no_fixedCosets`), hence an integrable function and the
  orbital integral \(0\).
- Choose completed coordinates \(P\) (`nonempty_fieldCompletedCoordinates`). The bijection
  `P.supportedRegularRepresentativesEquiv` pairs the base and extended representatives having a
  fixed coset, so that paired representatives correspond in Kottwitz's sense in the level
  `P.level`. For paired representatives, `P.compare_regularUnitOrbitalIntegrals`
  (`Langlands.BaseChange.Unitary.SimilitudeFieldOrbitalComparison`) gives equivalence of
  integrability and equality of the orbital integrals; its centralizer transport hypotheses are
  the measure conditions of `RegularStableMatching`, rewritten with
  `coe_centralizerIdEquiv`.

Integrability on the extended side follows from the base side through the bijection, and from
vanishing off the supported indices. Both signed sums, with all signs \(1\), reduce to sums over
the supported indices, and the bijection matches them term by term.
