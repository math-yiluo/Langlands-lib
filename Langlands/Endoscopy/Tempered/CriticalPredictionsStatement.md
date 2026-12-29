# Predictions on the simple sites at the assembled parameter

`CriticalPredictionsStatement` is a sufficient condition for
`CriticalDomain.Expansions` at a fixed standard degree. It concerns the
simple sites in the early critical comparisons of Arthur, §6.4,
pp. 330–332, and Mok, §7.4, pp. 201–204. Its finite set, conditional
tests and order of choices are internal to the specialization.

For each matched row with the prescribed assembly, place and spectral
tests, degree and smaller hypotheses, `CriticalRow.Predictions` uses the
same adelic setting as `CriticalRow.Expansion`. Given a comparison and
expansion related by `AtParameters`, choose the simple family, spectral
data, local realization at a site \(e\), and site labels. The target and
character of \(e\) must agree with those of the assembly.
`CriticalTrace.ReadsCharacters` relates the labels to the Hecke
determinants or permits a constant character.

For any `CriticalTrace.Cover` of this distinguished character, give
predictions on its finite set. `CriticalTrace.predict` extends them by
zero outside the cover. It also gives zero at every site other than \(e\)
if some multiplicity differs from two. Both `atTwist` and the ordinary
tests must hold with this specific extension. In particular the extension
is a choice in the hypotheses and makes no claim about an arbitrary
system of predictions.

* If some multiplicity differs from two, supply `Below` for the ranks and
  `SiteDetection.Sources` only at a detected site of the cover different
  from \(e\). There is at most one such site.
* If all multiplicities are two, there is no `Sources` requirement.
  For a regular row with several blocks, a detected second site satisfying
  `SiteParity.Second` needs component forms with the given determinant
  coordinates, general linear descent and regrouping.
* For every branch, give the local and geometric data in `Branches`
  with `Criteria.chosen`. This retains the selected regroupings, including
  equality of the selected characters. The supplied cover is available
  for the spectral expansions in those branches.

The conclusion concerns each row in the stated domain. The hypotheses
still include the adelic data, the realizations, the local decompositions
and the indicated regroupings. The statement does not establish that all
required globalizations belong to the domain.
