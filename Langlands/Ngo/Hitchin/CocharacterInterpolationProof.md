# Cocharacter transitions on the pointed family

`Langlands.Ngo.Hitchin.cocharacterInterpolation` proves
[`CocharacterInterpolationStatement`](CocharacterInterpolation.md),
the interpolation step of Ngô §5.5.1. The hypothesis
`MatchesGeometricModifications` identifies the component classes on
individual geometric curves. The proof constructs the transitions that
realize those classes simultaneously.

## A single square

Write $S$ for the pointed parameter scheme and $c$ for its parameter.
[`pointedModificationSquare`](PointedModificationSquareProof.md) gives a
marked square over the family with lifts to the toral scheme and to the
splitting scheme on the étale piece $D$. Their restrictions at the mark
are the tautological toral lift and the pullback of the fixed splitting
point. In `pointedFramedModification` the two lifts define a
`RegularTorusFrame` over the coefficient scheme. The first lift lies
over the regular open. For the second lift, the projection through $c$
coincides with the projection to the curve since $c$ is a morphism over
the curve.

Let $K$ denote the overlap and $u$ its unit given by the marked equation.
`FramedModification.exists_transitions` restricts the frame to $K$.
It applies [`cocharacterTransition`](CocharacterModification.md) in the
resulting chart to obtain a section $g_\nu$ for each cocharacter $\nu$.
By `eval_cocharacterTransition`, every character $\chi$ satisfies
\[
  \chi(g_\nu)=u^{\langle\chi,\nu\rangle}.
\]
The square, frame and unit are independent of $\nu$.

## Specializing the transitions

`FramedModification.exists_test` works over any test scheme of the
parameter base. `regularTorusChart` gives a closed mark and a cartesian
square of marks. Applying `markedModificationBaseChange` to this square
produces a marked modification on the pulled-back pieces. Its lifted
mark projects to the original lifted mark composed with the test map.
Thus restricting the two lifts along the projection $D'\to D$ gives a
frame with the prescribed values at the new mark.

Put $p_K\colon K'\to K$ for the overlap projection. The two paths from
$K'$ to $D$ through $D'$ and through $K$ agree by the pullback formula
for the map $K'\to D'$. Hence restricting the frame along either path
gives the same frame (`restrict_testPieceMap`). The character evaluation
part of `regularTorusChart` now applies to `testTransition`. For each
$\chi$ it gives
\[
  \chi(g'_\nu)=p_K^*(\chi(g_\nu))
     =p_K^*(u^{\langle\chi,\nu\rangle})
     =(u')^{\langle\chi,\nu\rangle},
\]
since pullback on units preserves integer powers and the new overlap unit
$u'$ equals $p_K^*u$. The arrows of the new square and $g'_\nu$ are
precisely those in `IsTestModification`, so the equivalence of modification
conditions holds by definition.

For a geometric point of $S$, apply this specialization to its spectrum.
Any torsor satisfying the test modification condition therefore satisfies
both premises of `MatchesGeometricModifications` on that geometric curve.
Its class is the prescribed $q_p(\nu)$, proving `GivesGeometricClasses`.
The separate [Picard modification statement](PicardModification.md)
addresses gluing the transitions to torsors over the family.
