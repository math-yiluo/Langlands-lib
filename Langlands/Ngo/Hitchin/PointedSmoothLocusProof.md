# A rational point over the smooth cameral locus in a dense pointed open

`Langlands.Ngo.Hitchin.pointedSmoothLocus` proves
[`PointedSmoothLocusStatement`](PointedSmoothLocus.md). The statement
isolates the intersection argument behind the smooth cameral parameters
used in Ngô Bảo Châu, *Le lemme fondamental pour les algèbres de Lie*,
Publ. Math. IHÉS 111 (2010), Lemmas 5.4.8 and 5.6.4
(`ngo-2010-fundamental-lemma-published`, SHA-256
`63ca68fc7eb1cc3797faeec044869838da310248be7332c47a1fd19ffc809309`). The
proof follows the route sketched on the statement page: evaluation at the
fixed mark as in §4.7.2, then the pointed scheme of §5.3.1.

Notation. The field $k$ is algebraically closed, $x$ is the fixed rational
mark of the curve $X$, and $c$ is the universal parameter `evaluation X e`
on the representing scheme $A$. Let $A_x\subseteq A$ be the open
`regularAt` of parameters that are regular semisimple at the mark, and let
$P$ be the pointed scheme `pointedSpace`. Write $f:P\to A$ for `forgetLift`
and $t:P\to T$ for the tautological toral lift `pointedToralLift`.

## The representing scheme is an affine space

`PointedSmoothLocus.irreducible_locallyOfFiniteType` shows that $A$ is
irreducible and locally of finite type over $k$. The split presentation
supplies a finite family of locally free modules $E_i$ with weights $w_i$
and a linear structure on $C$ for the twists $E_i\otimes D^{w_i}$. Apply
`firstJet` to the rational point $x$, a closed subscheme of length one:
every value at $x$ extends to a global section. By
`SectionCoordinates.restrict_surjective`, restriction of global sections to
$x$ is then surjective for each summand. The global sections are finite
dimensional by `SectionCoordinates.coherent_twist` and
`SectionCoordinates.finite_sections`. Hence `SectionCoordinates.adapted`
gives bases adapted to these restrictions.
`SectionCoordinates.sourceChart_isIso` shows that the resulting chart from
the affine space $\mathbb{A}(\textstyle\sum_i K_i;\ \mathbb{A}(\sum_i J_i;\ \operatorname{Spec} k))$
to $A$ is an isomorphism over $k$. Mathlib shows that affine space over an
irreducible scheme is irreducible. Its projection to the base is smooth for
a finite set of coordinates, hence locally of finite type. Both properties
pass to $A$ along the isomorphism.

## The marked regular open meets $V$

The map `rs.ι ≫ C.hom` is surjective, so some point $y$ of the regular
semisimple open lies over $x$. By `Scheme.Pullback.exists_preimage_pullback`
some point of the fibre $C_x$ lies over $y$. Point evaluation $A\to C_x$ is
surjective by `SectionCoordinates.of_firstJet firstJet`, the proof of
`PointEvaluationStatement`. A point $s\in A$ evaluating to this point
satisfies $c(\text{mark}(s))=y$ by `pointEvaluation_fst`, so $s\in A_x$.
Thus $A_x$ and $V$ are nonempty opens of the irreducible space $A$, and
`nonempty_preirreducible_inter` gives a point of $A_x\cap V$.

## The pointed scheme over $A_x$

By `pointed_toral_isPullback`, the structure map $P\to A_x$ is a base
change of the surjective toral map $\pi$, so it is surjective. Evaluation
at the mark on $A_x$ lands in the regular semisimple open.
`PointedSmoothLocus.etale_of_range` cancels the pullback square defining
the restriction of $\pi$ to that open. It shows that $P\to A_x$ is a base
change of this étale restriction, so it is étale. Two consequences follow.
First, $f^{-1}(V)$ is a nonempty open of $P$, since a point of $A_x\cap V$
lifts to $P$. Second, the structure map $P\to\operatorname{Spec}k$ is
locally of finite type, as the composite of an étale map, an open immersion
and the structure map of $A$.

## The rational point

The open $U$ is dense, so it meets $f^{-1}(V)$. The scheme $P$ is Jacobson
by `LocallyOfFiniteType.jacobsonSpace`, and `nonempty_inter_closedPoints`
provides a closed point $p$ of $P$ in $U\cap f^{-1}(V)$. Since $k$ is
algebraically closed, `pointOfClosedPoint` gives a section
$q:\operatorname{Spec}k\to P$ of the structure map whose image is $p$.
The point $z$ is $q$ regarded as a morphism over $k$.

## The required identities

Let $g:P\to A$ be $f$ regarded as a morphism over $k$. The parameter $a$
obtained from `pointedParameter` along $z$ is the pullback of $c$ along
$z\circ g$, by functoriality of `Over.pullback`. Hence `classify_evaluation`
identifies its classifying map with $z\circ g$. Its underlying map is
$f\circ z$, and its value at the closed point is $f(p)\in V$.

`PointedSmoothLocus.mark_map` shows that pulling the family back along a
rational point of $A$ carries the constant mark to the fixed mark. It
follows that the value of $a$ at the mark is $c\circ\text{mark}\circ f\circ z$,
which lies in the regular semisimple open because $f$ factors through
$A_x$. The pullback square gives $\pi\circ t=c\circ\text{mark}\circ f$.
Precompose with $z$ to get the second equation for the toral lift.
For the first equation, compose with $C\to X$. Since $\pi$ lies over $X$,
the composite $T\to X$ after $t$ equals $(C\to X)\circ c\circ\text{mark}\circ f$.
Here $(C\to X)\circ c$ is the projection of the family to $X$, and its
composite with the fixed mark is $x$ after the structure map of $A$. After
precomposing with $z$ this becomes $x\circ(\text{structure map of }A)\circ f\circ z$.
It equals $x$ because $z$ is a section of the structure map of $P$, which
is $(\text{structure map of }A)\circ f$.
Finally, smoothness of the cameral curve of $a$ is the hypothesis on $V$
applied to $a$.
