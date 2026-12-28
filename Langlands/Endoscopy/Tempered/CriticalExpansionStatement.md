# The restricted comparison from expansions at the critical parameters

`CriticalExpansionStatement` gives the restricted field of
`CriticalDomain.comparisons` and the finite-place implication of
`CriticalRestrictedStatement` for every index $H$ of a fixed standard
degree. The domain specifies the rows matched to a globalization. An
application must establish that the desired rows belong to it.

## Where the degree enters

For the local system and the comparison predicates $C$, assume
`(A.componentClaims C).Below H`. The expansion hypothesis
`CriticalDomain.Expansions` can use `CriticalSite.Lower` on each matched
row. This makes available the strictly smaller conclusions and the
proper residual Levi. Use of an ordered factor requires positive
degree of the other factor or the noncentrality condition of `Lower`.
The two later predicates are independent. There is no premise giving
either at $H$.

Assume spectral stabilization, triplet descent, the Hecke constituent
and realization results, the realization laws, and the two collections
of lemmas `FamilyHeckeLemmas` and `FamilyCofinalLemmas`. These are
separate mathematical inputs. The expansion hypothesis is uniform in
the proofs of finite-place products, the adjoint sign and sigma.

## One expansion for the whole row

For each assembled row with its finite tests, spectral tests and degree
bounds, `CriticalRow.Expansion` asks for a Hecke parameter and a twisted
diagram with spectra, endoscopic family, comparison data and formula.
The formula must satisfy induction and separation. There must also be
an automorphic model with the specified parameter data.

For every comparison and spectral expansion satisfying `AtParameters`
for those data, provide the simple sites, ranks and spectra. The central
subgroup off the simple sites is trivial. Maximal compactness and the
canonical half-mass condition use the same ordinary trace frames. Choose
a site, a homomorphism to its dual group, a realization of the row and a
prediction at every simple site. Two conditions concern these choices.

* `CriticalTrace.atTwist` uses the linear parameter of the assembled row
  and those predictions in the twisted calculation, including the two
  common-value conditions.
* `CriticalRow.Branches` uses `CriticalTrace.onSupport` on the same
  expansion. At the selected sites the tests are the regular and
  elliptic regroupings and descent of `atExpansion`. For a coupled
  singleton one needs them at the plane and at its distinct companion.
  In the other cases there is just one selected site. The local forms,
  coefficient data, finite covers and case-specific packet and
  localization requirements of `Branches` are still hypotheses.

At each remaining simple site the `other` test applies if at least one
of the following holds.

1. Some label in the relevant fibre at a level admits a selected
   inducing term.
2. A proper transferred component is nonzero on a symmetric test.
3. The prediction is nonzero.

In that event require component forms with the same regrouping test
and the intertwining identity wherever the component weight $i$ is
nonzero. An argument by vanishing must exclude all three alternatives.
The statement leaves this analysis and the construction of the
regroupings open. In particular, when applying the result one must
justify the intertwining identities independently of the critical
identity being deduced.

## Output

The restricted field includes both component readings and the
appropriate principal, companion and enlarged alternatives. Under
local compactness, the Haar and nonarchimedean hypotheses and the table
presentation, there is a selected index satisfying `FiniteAt`. That
condition uses the connected representative of the row, the projected
packet tests, the place Haar measure and the product packet measures.
It yields proportionality with a nonzero scalar under its realization,
induction and matching hypotheses. Determination of the scalar and
existence of globalizations for all required local data are separate
problems.

## Origin

For stabilization at pairs see Mœglin and Waldspurger, *Stabilisation
de la formule des traces tordue*, vol. 2, X.5.9–X.5.11, pp. 1218–1219
and X.8.1 (2), p. 1241. The comparisons at other data and the coupled
calculation occur in Arthur, *The Endoscopic Classification of
Representations* (2013), §5.2, pp. 263–268, and Mok, *Endoscopic
Classification of Representations of Quasi-Split Unitary Groups*,
arXiv:1206.0882v5, §6.2, pp. 160–163. The three support tests are an
internal sufficient criterion for using these comparisons. For the
critical cases see Arthur §6.4, pp. 330–332 and Mok §7.4, pp. 201–204.
For the connected qualification and the distinction between
proportionality and normalization see Atobe, Gan, Ichino, Kaletha,
Mínguez and Shin, *Local intertwining relations and co-tempered
A-packets of classical groups*, v3, Appendix D, pp. 180–182, especially
D.2.2.
