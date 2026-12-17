# Stabilizers under arbitrary base change

`Langlands.GroupScheme.affineStabilizers` proves `AffineStabilizersStatement`.
Let \(a:G\times_S X\to X\) be a group scheme action and \(b:T\to S\) any
morphism of schemes. Write \(F\) for pullback along \(b\), \(X_T=F(X)\),
and \(a_T\) for `Lie.pullAction b a`. Write \(p_a:I_a\to X\) for the
stabilizer projection `ActionStabilizer.stabProj a`. Its defining square
pulls back the graph \(\gamma_a=(a,\mathrm{pr}_2)\) along the diagonal
\(\Delta_X:X\to X\times_S X\).

## Comparing the projections over \(X_T\)

For the product comparison \(\delta_{U,V}:F(U\times_S V)\simeq
F(U)\times_T F(V)\), the two identities needed are
\[
  \delta_{X,X}\circ F(\gamma_a) = \gamma_{a_T}\circ\delta_{G,X},
  \qquad
  \delta_{X,X}\circ F(\Delta_X) = \Delta_{X_T}.
\]
The private lemma `map_graph` obtains the first identity from
`MonoidalActionMap.mapped_leftSMul` by cancelling the inverse product
comparisons on the source. The second follows by applying
`Functor.OplaxMonoidal.lift_δ` to the two identity maps of \(X\).

The functor \(F\) preserves pullbacks. Transporting the image of the
defining square by the two product comparisons therefore exhibits
\(F(I_a)\) as a pullback of \(\gamma_{a_T}\) along \(\Delta_{X_T}\).
`ActionStabilizer.pullback_stab` takes the resulting canonical
isomorphism \(e:F(I_a)\simeq I_{a_T}\). Its second projection identity
gives \(p_{a_T}\circ e=F(p_a)\).

## Comparing the fibres over a test scheme

On underlying schemes, `HomIsogeny.baseChange_isPullback` gives a
cartesian square for \(F(p_a)\) over \(p_a\), with bottom map
\(q:X_T\to X\). Replacing its upper left corner by \(I_{a_T}\) using
\(e\) makes its left edge \(p_{a_T}\). For any \(x:Y\to X_T\), paste
the pullback square of \(p_{a_T}\) along \(x\) to the left of this square.
The outer rectangle is a pullback over \(q\circ x\), so
`ActionStabilizer.pullback_fibre` gives an isomorphism
\[
  I_{a_T}\times_{X_T} Y \simeq I_a\times_X Y
\]
whose composite with the projection to \(Y\) is the original projection.

For \(Y=\operatorname{Spec} K\) with \(K\) algebraically closed,
\(q\circ x\) is a geometric point of \(X\) over the same field. If
\(a\) has affine geometric stabilizers, the right-hand scheme is affine
by hypothesis. `SchemeAction.HasAffineStabilizers.baseChange` applies
`IsAffine.iff_of_isIso` to conclude affineness of the left-hand scheme.
