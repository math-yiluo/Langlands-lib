# The ordinary adelic family from transfer links

Arthur, *The Endoscopic Classification of Representations*, §3.2,
pp. 134–136, uses elliptic relevant classes and the coefficient (3.2.4)
in the connected discrete comparison (3.2.3). In a quasisplit group the
stable distribution is obtained by subtracting the proper contributions.
`HeckeOrdinaryFamilyStatement` identifies the indices and coefficients
for this comparison in the adelic model of `Spectral.AdelicEndoscopicFamily`.
Its application to the stable traces uses `HeckeDiagram.Linked.stable`,
with the conventions of Mœglin and Waldspurger, *Stabilisation de la
formule des traces tordue*, vol. 2, X.5.7–X.5.8, pp. 1215–1217.

## The finite list at each level

Fix a site of the ordinary diagram. Each outgoing link has a realized
representative of its `ProperClass`. The set `bad` retains precisely those
finite places of the exceptional set of its transfer at which this datum
is ramified. The good-place condition on the transfer ensures that this
finds **all** the ramified finite places of the datum.

A class lies in the image of `Setting.EellOutside.toEell` at a finite set
$W$ of places exactly when its representative is unramified outside $W$.
The forward implication transports unramifiedness along the equivalence
with that representative. The converse uses the representative itself.
Equivalently, `bad` is contained in the finite part of $W$.

The set `active` at a finite level $V$ consists of all outgoing indices
with `bad` contained in $V$. For finiteness take an admissible set with
dense inertia outside it, supplied by diagram support at the zero test.
Adjoin the places of $V$. The set in question injects into the finite
image of the elliptic classes at this enlarged level. The enlargement
proves finiteness only. `exact_level` identifies membership at the
original level for every $W$, including levels that omit infinite places.
`GeometricLevels` means that at all large levels the lists of a given
Hecke diagram use this unramifiedness condition. `geometric` identifies
it with eventual equality to the constructed lists.

## Spectral family and chart

Given an adelic spectrum and one `DiscreteSource` at the level enlarged
by `bad` for each link, `family` uses the site's Weil and dual data,
its relevance and ramification predicates, the link representatives and
their realized centre coordinates. Distinctness follows from their
class equalities. At a quasisplit site, `isSelf_iff` and the characterization
of a principal datum by equality of the dual groups give `Exhausts true`.
At other sites there is no self index, hence `Exhausts false` with all
relevant elliptic classes, including the principal one if relevant.

Under reductivity of the matrix model and the diagonal Cartan hypothesis
on each endoscopic dual, `HeckeOrdinaryWeight.proper` identifies each MW
weight with the corresponding `D.proper` weight. Termwise substitution
gives the equality of the two `tsum` expressions. This equality alone
makes no assertion of summability.

`Model.chart` builds the ordinary chart at a quasisplit site with the
identity injection on classes. It retains the spectral inputs, size
compatibility, dictionary of test evaluations, matrix hypotheses and
`GeometricLevels`. For a family of these models satisfying `Linked` and
the diagram hypotheses `D.Inputs`, `StableValues` identifies the residual
at each nonnegative radius with the slice of the stable coefficients and
gives the sum of these residuals as the stable discrete value. This
module constructs the charts, proves the index and weight lemmas and
states the combined result. It does not construct the discrete sources
or prove the analytic hypotheses on the links.
