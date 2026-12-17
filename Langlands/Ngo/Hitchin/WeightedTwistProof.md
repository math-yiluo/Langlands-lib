# Linear presentation of a scalar twist

`Langlands.Ngo.Hitchin.weightedTwist` proves `WeightedTwistStatement`.
Given a weighted linearization `L` of a scheme over `Y` and a line bundle `D`,
`WeightedTwist.presentation L T` identifies the points of any representing
twist `T` on a test scheme $p:Z\to Y$ with families of sections

\[
  s_i\in\Gamma\bigl(Z,p^*(E_i\otimes D^{\otimes w_i})\bigr).
\]

The identification is natural in $Z$. For every frame $e:p^*D\simeq\mathcal O_Z$,
`WeightedTwist.compatible` says that contracting $s_i$ with the induced frame
of the tensor power gives the $i$th coordinate of `T.chart e x` under `L`.

## Transition and pullback formulas

For frames $e,e'$ let $r$ be the unit defined by $e'\circ e^{-1}$. Tensoring
frames multiplies their transition units. Induction from the canonical unit
comparison therefore gives $r^n$ on the $n$th tensor power
(`LineFrame.power_ratio`). The right tensor unitor carries an endomorphism of
the structure sheaf in the second factor to multiplication by its value at
one. Thus the two contractions satisfy

\[
   c_{e',n}(s)=r^n\,c_{e,n}(s)
\]

by `LineFrame.contract_change`. The starting frame for power zero respects
composition by `pullbackUnitComposition`, and tensoring respects frame
evaluation by `evaluateFrame_tensorPullbackTrivialization`. This proves
`LineFrame.power_restrict`. Applying `compHom_tensor` and
`tensorContraction_pullback` to the contraction and using naturality of the
right unitor gives its compatibility with iterated pullback. Evaluating that
identity on pulled sections gives `LineFrame.contract_natural`.

## Descent and the inverse map

Write $x$ for a `TwistedPoint` on $Z$. For every $f:W\to Z$ and frame $e$ on
$W$, take the $i$th coordinate of `x.coord f e` and apply the inverse of
$c_{e,w_i}$. The result is a section of the pulled-back twisted summand.
After any further pullback, one may use any frame on the new test. Indeed,
changing from the restricted frame to that frame multiplies both the
contracted section and the coordinate by the same power of the transition
unit, by the contraction formula and `L.homogeneous`. Injectivity of the
new contraction gives equality of the sections.

The proof of `descend` uses the inverse images in $Z$ of the trivializing
opens of $D$. For an open $U$ of $Z$, `openEquiv` identifies sections over
$U$ of a pullback to $Z$ with global sections of the direct pullback to $U$.
This follows from bijectivity of section pullback along the open immersion
and the comparison for composition of pullbacks. The identification carries
restriction to `PulledSection.map`. On an intersection we may compare both
restrictions in a single frame, so the ordinary sheaf gluing theorem applies.
On any framed test over $Z$, equality with the prescribed section follows by
checking it on the inverse images of the same cover. This also proves
uniqueness, which yields naturality of the descended sections.

Conversely, restrict the family of sections to each framed test, contract,
and apply the inverse coordinate equivalence of `L`. The two contraction laws
make these points a `TwistedPoint`. The composites are identities by equality
in every coordinate and uniqueness of descent, respectively. Composing this
equivalence with `T.points` gives the presentation. Its formula at the identity
of $Z$ gives the required frame compatibility.

## Relation to the characteristic scheme

Ngô Bảo Châu, *Le lemme fondamental pour les algèbres de Lie*, Publ. Math.
IHÉS 111 (2010), §4.2.3, p. 58, discusses the vector bundle structure on the
twisted characteristic scheme. The proof of Lemma 4.7.2, pp. 64–65, uses a
decomposition into powers of the twisting line after a finite étale cover.
The construction here explains the tensor powers given homogeneous coordinates
on the original scheme. It assumes the weighted linearization and does not
construct a splitting cover or prove the jet surjectivity of that lemma.

The registered source is `ngo-2010-fundamental-lemma-published`, SHA-256
`63ca68fc7eb1cc3797faeec044869838da310248be7332c47a1fd19ffc809309`.
