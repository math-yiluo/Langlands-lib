# Projecting the residual coefficient along a line

This is a nonarchimedean reduction for the determinant-minus-one case of
AGIKMS v3, Theorem 1.8.1(1), motivated by Lemma 2.1.8 and §§2.1–2.3.
It treats an open subgroup \(H\) of a possibly disconnected group \(G\).
For the intended application \(G\) is the full even orthogonal group
and \(H\) is its special orthogonal subgroup. A self-lift \(u_0\) of \(P\)
and a change of source \(\varepsilon:P\to D\) can both be outside \(H\).
The representative used in the restriction is \(u_0\varepsilon^{-1}\),
from \(D\) to \(P\).

## Data on the subgroup

`Component.ProjectedLine` starts with an ambient Jacquet line for a lift
from \(D\) to \(E\). Both radicals, the Whittaker subgroup, the two cell
representatives and this lift's representative lie in \(H\). A finite
family of projections intertwines the restricted inducing representation
with representations on a common vector space. The underlying linear
maps are independent of the parameter. Both inducing forms are sums of
forms pulled back under these maps. The target uses the projections
transported by the lift. The constituent Jacquet continuations use the
restricted cells and character, the same continuation domain, and the
respective ambient source and target convergence regions. The two regions
can differ.

With flat extensions of all ambient sections at every parameter,
`source_eval` and `target_eval` apply `project_continues` to the extended
inputs. This identifies both continued functionals on every fiber over
the continuation domain. `coefficient` then uses `coefficient_sum` to
move the projected sections through the standard intertwining integral.
This step uses closedness of the source Levi, smoothness of the constituent
representations, and preservation of the actual quotient measures by
`partQuotient`.

`OnSubgroup` requires smoothness and the existence of a realized standard
integral on each constituent satisfying the coefficient identity with a
common scalar \(C\). In `frequent` the witnesses can be chosen separately
at each parameter. The coefficient identity follows on the ambient group
on any accumulating set where these hypotheses and realization of the
ambient integral hold together inside the continuation domain. No
simultaneous absolute convergence of the two Jacquet integrals is required
on that set.

## Returning to the original source

`exceptional` applies `frequent` to the residual lift and feeds the
result into `Conjugator.exceptional_of_entry`. It assumes compact membership
of the source translation and the residual representative, Iwasawa
decomposition for \(P\), and identification of the translated residual
operator with the original ordered entry on the punctured germ. The
analytic inputs are meromorphicity of the coefficient and the tested
residual operator, a limit \(ca\to 1\) at zero, an analytic correction
\(\kappa\), the punctured identity \(a\kappa/r=1\) for the ordered pair,
and a normalized value for the original family on a set containing that
pair. The conclusion is the ambient `ExceptionalEquation`, with left
translation on the source and the transported target functional.

The reduction supplies neither the restriction decomposition nor the
common coefficient or normalization data. In particular it leaves the
identification of subgroup integrals with any concrete connected rational
model and its measures as a separate step.
