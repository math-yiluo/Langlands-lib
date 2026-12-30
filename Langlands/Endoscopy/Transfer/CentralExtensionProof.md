# Detecting matching by central translations and restricting to a Levi

`centralExtension` proves [CentralExtensionStatement](CentralExtension.md)
over a nonarchimedean local field of characteristic zero. It takes the
[matching comparison](Matching.md), the [central norm criterion](CentralNorm.md)
and the [constant term formulas](ConstantTerm.md) as hypotheses.

## Recovering an omitted equation

Write $S(p)$ for the normalized stable orbital integral of $g$ and $R_f(p)$
for the normalized source sum with the consistent representatives used by
`B.rows`. The matching comparison identifies the source sums for the given
and consistent representatives with the same discriminant multiple of a
raw transfer sum. Thus `detect` can use either family when passing between
`Matches` and the normalized equations.

Suppose the equations hold on the strong rows in $U$. For a strong row
$p$ outside $U$, the level set of $S(p)$ is an open neighborhood of $p$ by
[`stableLocal`](../SimultaneousTransfer/StableLocal.md). Both $U$ and the
strong rows have dense interior, the latter by
[`normDensity`](../SimultaneousTransfer/NormDensityProof.md) and
`NormData.rows_dense`. Hence the level set contains a point $q$ in both
interiors. In particular $R_f(q)=S(q)=S(p)$.

Continuity of central multiplication gives a neighborhood of the identity
in which $wp$ and $wq$ stay in this level set and $wq$ stays in $U$.
On the source side, local constancy and compact support of $f$ give a
neighborhood in which every translation fixes $f$ (`eventually_forall_mul_eq`).
Apply `CentralApproach` at $p$ with these two neighborhoods. It gives linked
translations $z,w$ satisfying the measure and relative factor conditions
with $wp\in U$. The central norm criterion gives compatibility, so both
translated rows are strong. Their equations give

$$R_f(wp)=S(wp)=S(p)=S(wq)=R_f(wq).$$

By [`CentralTranslation.Compatible.row_apply`](../GeometricTransfer/CentralCompatibility.md),
the two outer terms are the source sums at $p,q$ for the translated test,
multiplied by the same unit $a\in\mathbb C^\times$. Cancel $a$ and use
invariance of $f$ to obtain $R_f(p)=R_f(q)=S(p)$. This works also when
$S(p)=0$. The converse follows by restricting the normalized equations.

## Dense interior of the common rows

First work on all rational points of the auxiliary Levi. Use
[`LeviCoordinates.dense_pull`](../SimultaneousTransfer/NormDensity.md)
twice to obtain two dense open conditions.

* Upstairs, the image in the ambient auxiliary group lies in the interior
  of the regular locus. Regularity is invariant under rational twisted
  conjugacy because the twist is geometrically inner. In detail,
  [`full_torus` and `regular_of_geometric`](../SimultaneousTransfer/StableCentralizer.md)
  give a torus as the full centralizer and transport the regular model
  back along the inverse geometric conjugacy.
* Downstairs, the image in the ambient target lies in the interior of the
  strong norm locus. Here `NormData.strong_conj` supplies invariance.
  Pull this condition back to the auxiliary Levi along its continuous
  open projection.

Their intersection is dense and open. Its restriction to the regular
auxiliary Levi points remains dense because these points are dense by
`TransitionDensity.dense_regular` and carry the subspace topology.
Commutation of projection with the Levi inclusions puts this open set
inside the ambient rows. Intersecting the interior of the ambient rows
with the dense interior of the lower rows proves `denseCommon`.

## Constant terms

For a matching pair, the constant term formulas give the lower row
equations on the common rows. If the source constant term admits a transfer,
density and stable local constancy give matching of the two constant terms
by the individual constant term criterion. If `CentralApproach` holds on
the common rows, `detect` instead extends the equations just obtained.
Conversely, the matching target constant term itself witnesses existence
of a transfer.

For a finite family, apply this argument separately at each occurrence.
The resulting witnesses give the weighted formula wherever all the lower
rows are defined. Finally, if every applicable ambient matching locus is
empty, the vanishing clause of the constant term formulas uses only density
of the ambient rows and stable local constancy to give zero in the stable
quotient. This last step requires no lower matching datum.
