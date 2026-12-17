# Transfer on twisted cameral groups

`Langlands.Ngo.cameralTwistedTransfer` proves
[`CameralTwistedTransferStatement`](CameralTwistedTransfer.md). It applies
to a root subdatum $H$ of $G$ on common lattices, with reduced data,
finite root sets, finite free lattices and good characteristic for both
chosen bases. The twisted quotients, a map $\nu$ between them satisfying
`IsFramedTransfer`, and the two representing evaluations are given. The
proof works both for the fixed families and for the subgroups cut out by
the geometric root conditions.

The source is Ngô Bảo Châu, *Le lemme fondamental pour les algèbres de
Lie*, Publ. Math. IHÉS **111** (2010), Proposition 2.5.1 and its proof,
printed pp. 37–38 (`ngo-2010-fundamental-lemma-published`,
`Published - IHES 111 (2010).pdf`, SHA-256
`63ca68fc7eb1cc3797faeec044869838da310248be7332c47a1fd19ffc809309`).
The fixed case corresponds to the map on $J^1$ in the proof. The root
case expresses the restriction to $J$ using the description by root
conditions. Identifying a particular centralizer with this model is a
separate comparison.

## Constructing the homomorphism

Write $P=\nu^*M$ for the pullback of the ambient group. Apply the
pullback adjunction to the identity section on $P$ to obtain a section
of $M$. Evaluate in the common torsor and apply
[`transferFamilies`](CameralFrameTransfer.md), which restricts a family
along the map of framed lifts. In the fixed case surjectivity of the
endoscopic evaluation gives a morphism $m:P\to N$. In the root case the
ambient family lies in the root subgroup by the range equality for $M$.
`transferFamilies_mem` puts its restriction in the corresponding subgroup
for $H$, which is the range of the evaluation for $N$.

`family_iff` uses naturality of the pullback adjunction to turn equality
of families into the evaluation rule on every further test. Applied to
the identity section, this gives `universal_iff` since a section of $P$
is itself a map to that test. Thus $m$ satisfies the prescribed equality
on every framed lift, including over the discriminant. Injectivity of
the endoscopic family map gives uniqueness. It also detects equality on
products of arbitrary sections. The adjunction on points, evaluation
and restriction all preserve products, so $m$ is multiplicative on
generalized points and hence is a group scheme homomorphism.

## Invertibility over regular parameters

Take a parameter whose ambient image is regular semisimple. First choose
a section of the common torsor étale locally. In the two resulting charts
$\nu$ is split transfer. For a complementary half $F$ supplied by
`complementaryRoots`, `toralTransferFinite` factors the image of the
ambient discriminant as $\Delta_H(-1)^{|F|}r^2$. The basic open of this
product is contained in the basic open of $\Delta_H$. Pulling back the
inclusion with `regular_chart` proves regularity for $H$ in this frame.

Refine the cover by `ToralTwist.locally_frame_lift` to obtain a lift for
$H$. Express it in the outer frame induced by the chosen common section.
The resulting framed lift transfers to one for $G$ with the same Cartan
point. By the first clause of
[`cameralRegularEvaluation`](CameralRegularEvaluationProof.md), both
evaluations identify sections bijectively with values in the same split
torus. The matching equality then gives bijectivity of $m$ on sections.
The frame, lift and regularity restrict to every further test, so Yoneda
makes the pulled-back morphism an isomorphism. Finally
`isIso_comp_baseChange_iff` compares successive pullbacks with the direct
one and `isIso_of_baseChange_etaleCover` descends invertibility through
both covers.
