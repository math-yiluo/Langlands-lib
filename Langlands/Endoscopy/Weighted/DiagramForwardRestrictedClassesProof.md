# Rational classes under the forward Weyl comparison

`Langlands.Endoscopy.Weighted.diagramForwardRestrictedClasses` proves
[`DiagramForwardRestrictedClassesStatement`](DiagramForwardRestrictedClasses.md).
The class map is the one in (3)–(4) of Waldspurger, *À propos du lemme
fondamental pondéré tordu*, §5.4, pp. 153–154
(`waldspurger-2009-twisted-weighted-fl`, SHA-256
`dd496bd6ad951eae5585496abe3d46ecff353f4ba1888c4400ac5ad39cc9a647`).

The proof follows [`DiagramRestrictedClassesProof`](DiagramRestrictedClassesProof.md)
with `DiagramForwardEllipticFace` and `DiagramForwardRestrictedShift` in place
of `DiagramEllipticFace` and `DiagramRestrictedShift`. Besides the data
fields `w`, `face` and `small`, it uses only the fields `E.pull`, `T.center`
and `T.square`. These three have the same form in both pairs of structures.
The fields `inner`, which carry the forward convention, are not used. The
two private lemmas `eval_push` and `compare_levi` of
`DiagramRestrictedClassesProof` are imported with `open private`. Their
hypotheses involve standard faces only, not elliptic faces or restricted
shifts. The lemmas `maps_class`, `center_eq` and
`shift_square` are restated here for the forward structures with the same
proofs.

Use the notation of the statement page: $j$ and $i$ are the Lie maps of the
inclusions $R\to P$ on the cover and $S\to N$ downstairs.

## The two classes on the cover

Apply [`diagramInnerClass`](DiagramInnerClassProof.md) to `E.small` and to
`I` at the given regular ambient coordinates. For the barred toral point $t$
of $(u,v)$ and its nonempty rational locus $U$, the sets $C$ and $B$ are the
rational loci of `E.small.point t` and `I.point t`. Quasi-splitness of $R$
makes $C$ nonempty.

Let $x$ be the cocharacter tensor realizing `E.small.point t`, and let $y$ be
its image under the pushforward `E.face.push`. By `eval_push`, the value of
$y$ on a character $\chi$ is the value of $x$ on `E.face.pull χ`. By
`E.pull`, this is the value of `I.point t` on $w^{-1}\chi$, where $w^{-1}$
acts by `E.w.val.weightEquiv.symm`. Since `E.w` lies in the Weyl group of
$P$, `I.point t` and the point of $y$ are in the same Weyl orbit.

In `maps_class`, take a geometric conjugator for a member $X$ of $C$ using
`DiagramLieCoverTorus.mem_iff_vec`. Composing it with the inclusion
conjugates the extension of $jX$ to the toral vector of $y$. This uses
naturality of scalar extension and of the adjoint action, and
`DiagramLeviCoverProof.vec_torus` for `E.face.torus`. Then
`StableToralClassProof.mem_of_orbit_eq` gives $jX\in B$.

## The central terms and the shifted classes

Apply [`diagramLeviShift`](DiagramLeviShiftProof.md) to `T.small` and to `D`.
This gives transported central elements $Z$ and $Z'$ over the same ambient
parameter $\bar Z$. By `DiagramLieCoverClass.central_eq`, their extensions
are the toral vectors of the respective central coordinates. In `center_eq`,
`T.center` after scalar extension (`DiagramLeviShiftProof.baseChange_comm`)
identifies the pushed smaller central coordinates with the larger ones.
Then `vec_torus` for `T.face.torus` shows that $iZ$ and $Z'$ have equal
extensions. Since scalar extension is injective on rational Lie vectors
(`Lie.lieKernelMapLinear_base_injective`), $iZ=Z'$.

Let $f$ and $d$ be the shifts by $Z$ and $iZ$. Functoriality of the
differential, applied to `T.square`, and linearity of $i$ give
$i(fX)=d(jX)$ for every $X$ (`shift_square`). Hence $i$ maps $f(C)$ into
$d(B)$. By `diagramLeviShift`, these two sets are the rational loci of the
two shifted toral points, the larger shifted point is regular, and each set
consists of the rational points geometrically conjugate to any one of its
members.

## Representatives and transporters

`compare_levi` applies to $V=f(C)$, $W=d(B)$ and the standard face
`T.face`. Its proof takes the split torus of `T.face.split`, whose
centralizer in $N$ is $S$. By
[`regularToralStabilizer`](RegularToralStabilizerProof.md) and
[`leviLieClasses`](LeviLieClassesProof.md), the rational stabilizer in $N$
of each $ix$ with $x\in V$ lies in the image of $S(F)$. The lemma sends a
family of representatives of the $S(F)$-orbits in $V$ to one for the
$N(F)$-orbits in $W$. From such a family and the stabilizer containment it
gets the following: an element $k$ of $N(F)$ carries $ix$ to $iy$ exactly
when $k$ is the image of an element of $S(F)$ carrying $x$ to $y$. Every
point of $W$ is conjugate to some $ix$.

Rewriting these three conclusions with $i(fX)=d(jX)$ gives the transporter
equivalence, the coverage of $B$ and the transport of representative
families required by `DiagramForwardRestrictedShift.IdentifiesClasses`.
