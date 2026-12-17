# Effective descent of framed loop classes

`Langlands.GroupScheme.Loop.loopClassDescent` proves
`LoopClassDescentStatement`. Let $G$ be smooth and affine over the disc
of a field $K$, let $f\colon A\to B$ be a faithfully flat map of
Noetherian $K$-algebras, and let $g\in G(B((t)))$. Assume the class of
`ofLoop G g` has equal images under every pair of $K$-algebra maps
$B\rightrightarrows C$ agreeing on $A$. We construct a framed torsor
on $\operatorname{Spec} A[[t]]$ whose class pulls back to this one.

## From coefficient tests to a disc cocycle

Set $R=A[[t]]$ and $S=B[[t]]$. By `faithfullyFlat_powerSeries_map`,
faithful flatness of $f$ passes to $R\to S$ under the Noetherian
hypotheses. The overlap of the affine cover has ring $D=S\otimes_R S$.
The hypothesis applies to $D$ itself as a coefficient algebra, using
the two maps $B\to D$ obtained by taking constant series and then the
two factor maps. These maps agree on $A$. The test allows an
arbitrary $D$, even if it is non-Noetherian.

Let $g_1,g_2$ be the pullbacks of $g$ to $D[1/t]$ via the factor maps.
`exists_transition_cocycle` extends $g_1^{-1}g_2$ to a point over $D$.
The key is the map $w\colon D\to D[[X]]$ of `exists_discOverlap_map`.
It sends $t$ to $X$ and on each factor acts coefficientwise by the
corresponding map $B\to D$. Thus the test above and `ofLoop_rel_iff`
give integrality of the image of $g_1^{-1}g_2$ in $G(D((X)))$.
Since $w$ reflects divisibility by each power of $t$, every coordinate
of the transition already comes from $D$. Flatness makes $t$ regular
on $D$, so the coordinates lift uniquely and satisfy the equations of
the affine group. This avoids any assumption that $D$ is separated for
the $t$-adic topology.

The triple overlap is flat over $R$ and the group is separated. Hence
`Framed.ext_on_puncture` reduces the cocycle law to the identity
$$
 (g_1^{-1}g_2)(g_2^{-1}g_3)=g_1^{-1}g_3
$$
on the puncture. Write $\xi$ for the resulting cocycle.

## Descending the frame

`exists_class_of_cocycle` uses `CocycleTorsor` to obtain a left torsor
with a section $s$ over $S$ satisfying $s_1=\xi_{12}\cdot s_2$.
Smoothness of $G$ gives smoothness of the torsor by descent, so the
surjective torsor map is fppf. Over the punctured overlap we have
$$
 g_1\cdot s_1=(g_1\xi_{12})\cdot s_2=g_2\cdot s_2.
$$
The punctured cover is the base change along $R\to R[1/t]$ by
`puncture_isPullback`, so it is an effective epimorphism. Thus
`CocycleTorsor.exists_desc` descends $g\cdot s$ to a section over
$R[1/t]$. The trivialization
$h\mapsto h\cdot s$ over $S$ carries the original loop frame to the
pullback of that section. This identifies the framed classes after
extension by $f$, as required. The descended torsor need not be given
with a trivialization over $R$.
