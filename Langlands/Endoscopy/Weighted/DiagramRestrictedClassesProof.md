# Rational classes in a restricted covering diagram

`Langlands.Endoscopy.Weighted.diagramRestrictedClasses` proves
[`DiagramRestrictedClassesStatement`](DiagramRestrictedClasses.md). The class
map is the one in Waldspurger, *À propos du lemme fondamental pondéré tordu*,
§5.4, pp. 153–154, (3)–(4) (`waldspurger-2009-twisted-weighted-fl`, SHA-256
`dd496bd6ad951eae5585496abe3d46ecff353f4ba1888c4400ac5ad39cc9a647`).
The proof uses the rational Levi comparison to transport representatives
and then recovers each individual transporter from the stabilizer inclusion.

Use the notation of the statement page. The inclusions $R\to P$ on the
cover and $S\to N$ downstairs induce Lie maps $j$ and $i$, respectively.
Write $\pi:S(F)\to N(F)$ for the map on rational points. The extension
$K/F$ is an algebraic closure in characteristic zero.

## The two classes on the cover

Apply [`diagramInnerClass`](DiagramInnerClassProof.md) to `E.small` and `I`
at the given regular ambient coordinates. For the barred toral point $t$ of
$(u,v)$ and its nonempty rational locus $U$, the two sets $C$ and $B$ are
the rational loci of `E.small.point t` and `I.point t`. Quasi-splitness of
$R$ makes $C$ nonempty.

Write $x$ for the cocharacter tensor realizing the smaller point. The lemma
`eval_push` evaluates the image of $x$ on a character $\chi$ by evaluating
$x$ on `E.face.pull χ`. On pure tensors this is the pairing identity in the
standard face, and additivity gives it on all tensors. By `E.pull`, the
result is the value of `I.point t` on the inverse Weyl translate of $\chi$
by `E.w`. Thus the pushed toral point lies in the Weyl orbit of `I.point t`.

In `maps_class`, take a geometric conjugator for a member of $C$ using
`DiagramLieCoverTorus.mem_iff_vec`. Its image conjugates the extension of
$jX$ to the pushed toral vector by naturality of scalar extension and the
adjoint action, and by `DiagramLeviCoverProof.vec_torus` for `E.face.torus`.
The lemma `StableToralClassProof.mem_of_orbit_eq` now gives $jX\in B$.

## The central terms and the shifted classes

Apply [`diagramLeviShift`](DiagramLeviShiftProof.md) to `T.small` and `D`.
Choose the transported central elements $Z$ and $Z'$ over the same ambient
parameter. Their extensions are exactly the toral vectors of the respective
central coordinates by `DiagramLieCoverClass.central_eq`. In `center_eq`,
scalar extension of `T.center` identifies the pushed smaller coordinates
with the larger ones. Applying `vec_torus` to `T.face.torus` gives equality
of the extensions of $iZ$ and $Z'$. Injectivity of scalar extension gives
$iZ=Z'$.

Let $f$ and $d$ be the shifts by $Z$ and $iZ$. Functoriality of the
differential applied to `T.square` and linearity of $i$ give
$i(fX)=d(jX)$ for every $X$ (`shift_square`). Consequently $i$ maps
$V=f(C)$ into $W=d(B)$. The bijections from `diagramLeviShift` identify
$V$ and $W$ with the rational loci of their shifted toral points. The
larger point is regular.

## Representatives and transporters

In `compare_levi`, connected reductivity of $N$ descends from the pinning
over $K$ by `IsConnectedReductive.of_fieldExtension`. The field
`T.face.split` presents $S$ as the centralizer of a split subtorus in $N$.
For each $x\in V$, [`regularToralStabilizer`](RegularToralStabilizerProof.md)
shows that the full centralizer of $ix$ is a maximal torus. Hence
[`leviLieClasses`](LeviLieClassesProof.md) puts the rational stabilizer of
$ix$ in the image of $\pi$. Fixing just one $x\in V$, the geometric
conjugacy descriptions from `diagramLeviShift` identify $V$ and $W$ with
the rational points in the geometric orbits of $x$ and $ix$. The last
clause of `leviLieClasses` now sends any family of representatives in $V$
to representatives in $W$ with the same indices.

For the pointwise claim, `compare_orbits` chooses representatives $X_a$
using the quotient of $V$ by the restriction of the $S(F)$-orbit relation.
Write $x=l\cdot X_a$ and $y=m\cdot X_b$. If $k\cdot ix=iy$, equivariance
(`GeometricLie.target_smul`) gives

$$
  (\pi(m)^{-1} k\,\pi(l))\cdot iX_a = iX_b.
$$

Separation in the larger family forces $a=b$. The element on the left
therefore stabilizes $iX_a$ and belongs to the image of $\pi$. Cancelling
the outer factors gives $k=\pi(u)$. The differential $i$ is injective
because the centralizer inclusion is monic. Thus $u\cdot x=y$, and the
converse follows by equivariance. Coverage by the larger family also shows
that every element of $W$ is conjugate to some $ix$ with $x\in V$.

Finally, substituting $x=fX$ and using `shift_square` gives the transporter
and coverage assertions in the coordinates on the cover. Applying the same
equality pointwise to any supplied representative family gives the last
clause of the statement. This argument requires no finiteness of the sets
of rational orbits.
