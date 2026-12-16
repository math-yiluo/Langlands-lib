# Affine geometric stabilizers

For an action \(a:G\times_S X\to X\), the scheme `ActionStabilizer.stab a`
is the pullback of \((a,\mathrm{pr}_2)\) along the diagonal of \(X/S\).
Its projection `stabProj a` to \(X\) has fibre over \(x\) representing
the elements fixing \(x\), with the scheme structure given by this
equalizer condition.

`SchemeAction.HasAffineStabilizers` requires this fibre to be affine
for every \(x:\operatorname{Spec} K\to X\) with \(K\) algebraically
closed. This is the condition on the action in Ngô, *Le lemme fondamental
pour les algèbres de Lie*, §7.1.3, p. 111. In particular it concerns
the whole stabilizer scheme, including any nonreduced structure.

`AffineStabilizersStatement` expresses the following part of the
base change assertion on p. 112. For any \(b:T\to S\), the pullback
of the stabilizer scheme is isomorphic over \(X_T\) to the stabilizer
scheme of the pulled-back action `Lie.pullAction b a`. For any
\(Y\to X_T\), the two stabilizer fibres computed using \(Y\to X_T\)
and \(Y\to X_T\to X\) are isomorphic over \(Y\). Thus the affine
stabilizer condition persists over \(T\). These assertions about the
projections are statements of scheme isomorphism and apply to general
group schemes.
