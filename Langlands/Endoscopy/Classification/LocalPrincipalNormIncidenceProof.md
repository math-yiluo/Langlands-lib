# Proof of the pinned norm incidence criterion

`PrincipalCuts.normIncidence` proves
[`NormIncidenceStatement`](LocalPrincipalNormIncidence.md) by comparing all
intersections at a single geometric target point $d=\bar\delta$, the extension
of the rational point supplied by `Row.OverNorm`. Write $E_S$ and $E_{T_i}$
for entry into the respective geometric chamber images by conjugation, and
put $E(i)=E_{T_i}(d)$.

## From rational intersections to geometric entry

`hits_iff_enters` applies the first part of
[`SimultaneousTransfer.leviChamber`](../SimultaneousTransfer/LeviChamberProof.md).
For a chamber $C$ with chart $j$, it identifies rational conjugacy into
$j(C(F))$ with geometric entry after extension of scalars. Here $C(F)$
means `LeviCoordinates.rationalPart C`. In the coordinates of an `OrbitModel`,
`Orbit.Intersects` tests the inverse image of $j(C(F))$. The model carries
each conjugator to a rational conjugator by `OrbitModel.action`, and its
group isomorphism is surjective, giving the converse.

Geometric entry is invariant under twisted conjugacy. In `enters_conj_iff`,
if $p^x=q$, a witness $y$ for $p$ gives the witness $x^{-1}y$ for $q$, and a
witness $y$ for $q$ gives $xy$ for $p$. Both calculations use the right
action identity $(p^x)^y=p^{xy}$.

## A common label

For each source orbit $x$, let $s_x$ be its representative in rational
coordinates. Unfolding [`NormData.Related`](../SimultaneousTransfer/GeometricNorm.md)
gives a parameter $t$ and conjugators $a,b$ with
$p(t)^a=\bar s_x$ and $q(t)^b=d$ for the two pinned torus images. Thus

$$
 E_S(\bar s_x) \iff E_S(p(t))
 \iff \exists i,\ E_{T_i}(q(t))
 \iff \exists i,\ E(i).
$$

The middle step uses `NormChambers` at $t$ with the strongly regular
rational witness $\delta$ and the conjugacy witnessed by $b$. Although $t$
can depend on $x$, the last test depends only on $d$. For each target orbit,
`Row.OverNorm` gives geometric conjugacy of its extended representative to
$d$ directly. Its rational intersection at label $i$ is therefore equivalent
to $E(i)$.

If $E(j)$ holds, separation at $d$ gives $E(i)\iff j=i$. Hence `some j`
satisfies both clauses of [`Row.Incidence`](LocalPrincipalIncidence.md).
If no label occurs, all the intersection tests fail and `none` works.
This includes the case of an empty label type. The source can be empty.
The [row structure](LocalPrincipalTerms.md) requires a nonempty target,
but the proof chooses no representative from either finite set.
