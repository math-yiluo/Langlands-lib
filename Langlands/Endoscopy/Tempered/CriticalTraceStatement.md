# Simultaneous comparisons at the critical parameter

`CriticalTraceStatement` specializes the adelic, ordinary and simple-site
comparisons together. The point of using a single spectral expansion is
that a prediction subtracted in the twisted calculation must be precisely
the one restored in the ordinary calculation. The statement is an internal
consequence of `CriticalMWStatement`, `CriticalProperStatement` and
`CriticalSitesStatement`.

## The expansion

Assume spectral stabilization, triplet descent, the Hecke constituent and
realization results, the realization laws and the identity-test theorem.
Fix the finite-place product, adjoint sign and `SigmaStatement` inputs.
Start with a critical row, its assembly and degree facts. At the resulting
linear parameter $\varphi$ use comparison data for a twisted diagram,
an adelic formula with its induction and separation hypotheses and the
general linear `ParameterData` for an automorphic model. The conclusion
first gives a comparison and a spectral expansion satisfying
`AtParameters`. They precede the choice of simple sites, spectra on
those sites and predictions.

Choose those sites and spectra. Assume the auxiliary central subgroups
are trivial off the simple sites. On the simple sites require maximal
compact subgroups at infinity and `CanonicalHalfMass` for the corresponding
trace frames. Write $J$ for the family using the ordinary inputs and the
class expansion just obtained. Fix a site, a homomorphism into its datum
group and a prediction $M_j$ on each simple test space.

## The twisted input

`CriticalTrace.atTwist` requires the reference cocycle to be trivial
on the homomorphism, the square of the twist to belong to the dual group
and the ambient parameter centralizer to be reductive and connected.
It requires a barred group and `TwistedValues` for it. In particular,
`regular_value` identifies every regular Weyl value with the common
value and `elliptic_value` identifies every chosen elliptic value with
that same value. These identifications are inputs.

For each source test, on cofinally many levels with the outside units,
every display of nonzero pairs representing that test must give discrete
blocks and the specified regular regrouping at the radius and class of
$\varphi$. For each matching family the elliptic regrouping uses the
actual support, diagram coefficients and predictions. Both regroupings
use the sign from the chosen `TwistedValues`.

## What the comparison supplies

`CriticalTrace.Ready` gives admissibility, symmetric transfer, trivial
auxiliary central subgroups, resolutions with spectral bounds and coverage
at this radius and class, and `Balanced J φ M`. `Block` asks for a block
realization with identity source symmetries and the infinite and all finite
models. It suffices for lifting at that site. `Half` asks for simple twist
data and a subsingleton outer group. It suffices for the coefficient $1/2$.

The two fields of `Criteria` are instantiated by `atExpansion` at the
same expansion, spectra and predictions.

* For `other`, every test at the site must have a level representative and
  a matching proper family for which the ordinary remainder equals the
  sum over the active proper data plus $M_j$ on that test. If this holds
  off a specified finite set, the residual distributions agree there
  (`Away`).
* For `regroup`, choose fibres satisfying both descent identities. On
  cofinally many levels for each test require the regular regrouping and,
  for every matching level family, the elliptic regrouping with the
  prediction inserted at `none` alongside the active proper terms at
  `some`. Given simple twist data at the site and the component-form
  identities, these conditions imply `ClassicalComparison` there.

The implication leaves both tests as hypotheses where they are used.
It does not establish the proper sum identity or construct the geometric
regroupings.

## Sources

For stabilization at pairs see Mœglin and Waldspurger, *Stabilisation de
la formule des traces tordue*, vol. 2, X.5.9–X.5.11, pp. 1218–1219 and
X.8.1 (2), p. 1241. For the parameter and the ensuing comparisons see
Arthur, *The Endoscopic Classification of Representations* (2013),
pp. 134–137, 144–145, 185–209 and 263–265, and Mok, *Endoscopic
Classification of Representations of Quasi-Split Unitary Groups*,
arXiv:1206.0882v5, pp. 88–90, 92–94, 117–135 and 160–162. The common
twisted value is used in Arthur before (5.2.5) and in Mok in the
deduction of (6.2.3).
