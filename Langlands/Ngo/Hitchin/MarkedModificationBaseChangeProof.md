# Base change of the marked modification square

`Langlands.Ngo.Hitchin.markedModificationBaseChange` proves
[`MarkedModificationBaseChangeStatement`](MarkedModificationBaseChange.md).
This is a geometric lemma for comparing a modification in a family with its
fibres in the setting of Ngô, *Le lemme fondamental pour les algèbres de Lie*,
p. 98, Proposition 5.5.1. The proposition concerns interpolation of component
maps. The lemma treats the square and the data used to form the transition.

## The square and the lift

Write $U',D',K'$ for the three objects obtained by `Over.pullback f`,
where $f\colon S'\to S$. Denote their projections to the original schemes by
$\pi_U,\pi_D,\pi_K$. The structure maps of $U'$ and $D'$ are open and étale,
respectively, by base change. For the overlap, `family_isPullback` identifies
$K'$ with the pullback of $K\to D$ along $\pi_D$. Since $K$ is the pullback
of $U$ along $D\to S$, this also exhibits $K'$ as the pullback of $U'$ along
$D'\to S'$. The proof in `modificationOverlap` uses `IsPullback.paste_twist_right`
with the projection identities for the actual maps `Over.pullback f` gives.

The same pasting lemma applies to the cartesian lift $d\colon Z\to D$.
Given the prescribed pullback $Z'$ with maps $b\colon Z'\to Z$ and
$z'\colon Z'\to S'$, the map $d'=(d\circ b,z')$ to $D'$ identifies $Z'$
with $D'\times_{S'}Z'$ over $Z'$.

## Excision

Both the image of $U'$ and the image of $z'$ are the inverse images under
$f$ of the corresponding original images. They are therefore complementary.
Also $z'$ is a closed immersion. Let $I$ be the vanishing ideal of the
closed complement of $U'$ in $S'$. In `excisionOfCartesian`, the inclusion
of the image of $z'$ in the support of its kernel gives $\ker(z')\le I$
by `le_support_iff_le_vanishingIdeal`. As $I$ is the kernel of the inclusion
of its subscheme, `IsClosedImmersion.lift` factors this inclusion through
$z'$. Restricting the cartesian lift along that factorization gives an
isomorphism over the reduced complement. This argument forms the reduced
complement on $S'$ itself and requires no compatibility of reduction with
base change.

## Equation and unit

The parameter is $t'=\pi_D^*t$. Cancelling the pullback square for $D'$
from the square for $Z'$ shows that $d'$ is the pullback of $d$ along
$\pi_D$. Hence for any scheme $Y$ and $g\colon Y\to D'$, vanishing of
$g^*t'$ is equivalent by `M.equation` to a factorization of $\pi_D\circ g$
through $d$. The pullback property lifts such a factorization to one through
$d'$, and composition with $b$ gives the converse. This retains the full
scheme structure even for nonflat $f$.

Finally `Units.map` pulls the unit back along $\pi_K$. Its underlying
section equals the restriction of $t'$ because `M.unit_eq` gives this
identity before base change and $\pi_D\circ j'=j\circ\pi_K$. The two
pullback formulas for the parameter and unit hold by construction, and the
first projection of $d'$ gives the remaining compatibility.
