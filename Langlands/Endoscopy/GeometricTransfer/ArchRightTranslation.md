# Right pullback and distribution support

Suppose $P$ acts on a space of tests on $G$ by $Pf(x)=f(xz)$ and
the projection $p$ to the support space satisfies $p(xz)=e(p(x))$
for a homeomorphism $e$. These hypotheses include the case of left
translation by a central element.

`word_mulRight` commutes every word of left regular Lie derivatives
through $P$. The induction step identifies the two functions of $y$
to be differentiated at the identity using $(y^{-1}x)z=y^{-1}(xz)$.
The topological support pulls back by right multiplication, so
`Space.pullStage` takes the stage with support bound $K$ to that with
bound $e^{-1}(K)$. In the compact-open coordinates of `ArchStageTopology`,
each word coordinate changes by continuous precomposition.
`Space.continuous_mulRight` then uses the inductive limit property.

For any orbital space, `ArchOrbital.TestPullback` records a continuous
map $m$ on points, a continuous linear pullback on tests and a linear
map on the quotient compatible with it. The quotient topology gives
continuity of the latter. If $m(S)\subseteq R$, a test supported away
from $R$ pulls back to one supported away from $S$. Consequently the
transpose sends distributions supported on $S$ to distributions
supported on $R$. If $m$ maps each orbit into the orbit given by a
specified transformation of the indices, the image of a finite set
of orbit indices gives `TestPullback.geometric`.

These are consequences of the test and distribution topologies in
Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 1,
I.5.2, pp. 120–122, expressed using `ArchTest` and `ArchLocalization`.
