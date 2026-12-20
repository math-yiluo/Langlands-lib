# Base change of the toral cover and the regular torus chart

`Langlands.Ngo.Hitchin.torusChartBaseChange` proves
[`TorusChartBaseChangeStatement`](TorusChartBaseChange.md), the passage of
the toral data of Ngô, *Le lemme fondamental pour les algèbres de Lie*,
§§5.3–5.5, to an arbitrary change of curve $q:X'\to X$. The proof follows the
statement: a cartesian square gives the properties of the cover, the pullback
adjunction gives the action, and a comparison of frames gives the chart.

Write $T'=T\times_X X'$ and $C'=C\times_X X'$, let $p_T:T'\to T$ and
$p_C:C'\to C$ be the first projections, and let $\pi'$ be the pullback of
$\pi$, whose underlying morphism is `((Over.pullback q).map π).left`. Write
$e$ for the inverse of the hom-set bijection of the adjunction
`Over.mapPullbackAdj q`. It sends a point $R\to Y\times_X X'$ over $X'$ to the
point of $Y$ over $X$ with the same source, obtained by composing with the
first projection.

## The cover

`isPullback_pullback_map` shows that the square formed by $p_T$, $\pi'$, $\pi$
and $p_C$ is cartesian. Its composite with the square defining $C'$ is the
square defining $T'$, so `IsPullback.of_right` applies. Finiteness, flatness
and surjectivity of $\pi'$ follow by `MorphismProperty.of_isPullback`, since
the three properties are stable under base change.

`etale_restrict_of_isPullback` treats étaleness over an open. For any
cartesian square with right vertical side $\pi$ and lower side $a$, the
restriction of the left vertical side to the preimage under $a$ of an open
$U$ is a base change of $\pi|_U$. It then inherits étaleness. The proof
pastes the square with the square of `isPullback_morphismRestrict`, and the
lift into the restricted square comes from the universal property of
`isPullback_morphismRestrict π U`. The argument is the one of
`CameralReducedProof.isPullback_restrict_pullbackSnd`, stated here for an
arbitrary cartesian square instead of a chosen pullback. Applied to the
square above, it shows that $\pi'$ is étale over $p_C^{-1}(\mathrm{rs})$.

## The action

The lemma `Lie.pullAction_apply` says that $e$ carries the pulled back action
to the original action: $e(g\cdot x)=\beta(g)\cdot e(x)$, where $\beta$ is
`baseChangePointsEquiv q`. Naturality of the adjunction in the second variable
(`homEquiv_naturality_right_symm`) gives $e(t\circ\pi')=e(t)\circ\pi$.

- `pullAction_isInvariant`: apply $e$ to both sides of
  $(g\cdot t)\circ\pi'=t\circ\pi'$. By injectivity of $e$ and the two
  formulas, the claim becomes invariance of $\pi$ for the original action.
- `simplyTransitiveOver_pullAction`: given $t,t'$ over $R$ with
  $t\circ\pi'=t'\circ\pi'$ landing in $p_C^{-1}(\mathrm{rs})$, the points
  $e(t),e(t')$ have equal images under $\pi$. These images lie in rs, because
  $e(t)\circ\pi$ has the underlying morphism of $t\circ\pi'$ followed by
  $p_C$. The hypothesis gives a unique $w$ with $w\cdot e(t)=e(t')$. Its
  inverse image under $\beta$ moves $t$ to $t'$, and uniqueness transfers
  through the bijections $e$ and $\beta$.

## The chart

Let $V$ be a test scheme over $C'$. It is a scheme over $X$ in two ways:
through $p_C$ followed by $C\to X$, and through $C'\to X'$ followed by $q$.
The two structure maps agree by the pullback condition. `compare` is the
identity of $V$, regarded as a morphism between these two objects of the slice
over $X$. For a frame $F$ over $V$ for the pulled back cover,
`compare_outerPoint` and `compare_toralPoint` identify the composites of
`compare` with $e$ of the outer frame and with $e$ of the toral lift. They are
the outer frame and the toral lift of `RegularTorusFrame.project`.

`project_move` shows that projecting the moved frame equals moving the
projected frame:
`(F.move (Z.pullback q) α' hπ' g).project q = (F.project q).move Z α hπ g`.
Write $g=(g_W,g_\Theta)$, and let $t$ and $f$ be the toral lift and the outer
frame of $F$, as points over $X'$. A frame is determined by its lift and outer
frame. The lifts agree by `project_move_b`. The projected lift of the moved
frame is $e(\gamma\cdot t)$, where $\gamma$ is $f$ followed by the pullback of
the coordinate of $g_W^{-1}$. By `Lie.pullAction_apply` this is
$\beta(\gamma)\cdot e(t)$. Naturality of the adjunction rewrites $\beta(\gamma)$
as $e(f)$ followed by the original coordinate of $g_W^{-1}$.
`SchemeAction.naturality` along `compare` and the two comparison identities
then give the lift of the moved projected frame. The outer frames agree by
`project_move_w`. The deck transformation of `DeckSections.pullback` is the
pullback of the original one. Naturality of the adjunction moves it past $e$,
and `compare_outerPoint` identifies the result with the projected outer frame
followed by the deck transformation of $g_\Theta^{-1}$.

Finally, `RegularTorusChart.pullback` evaluates the new chart on $F$ and a
point $j$ as the original chart on `F.project q` and `baseChangePointsEquiv`
of $j$. The required equation for the pulled back chart is therefore the
equation for the original chart in the frame `F.project q`, after rewriting
with `project_move`. The hypothesis `RespectsDeck` supplies it with the same
group element and character. The invariance witness required in the
statement is `pullAction_isInvariant`.
