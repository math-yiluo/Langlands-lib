# Specializing the Plancherel comparison at a regular point

In `Langlands.Endoscopy.GenericIntertwining.SameLeviFamily`, let
\(J_s(P,Q)\) denote the unnormalized operator from the induction for
\(P\) to the induction for \(Q\), with scalar normalizer \(r_s(P,Q)\).
The parameter space is a complex normed space. The inducing representations
\(\pi_s\) of the common Levi have one carrier.

`RegularReturnAt K π J r P Q s₀` asks that at \(s_0\) the two entries
\((P,Q)\) and \((Q,P)\) of \(J\) satisfy `LeviParabolic.HolomorphicEntryAt`
for \(K\), and both scalar functions be analytic. Operator regularity
means that the image of each flat family is locally a finite sum of
flat families with analytic coefficients.

`PlancherelOn.specialize` assumes `PlancherelOn S π J r`, membership of
\(P,Q\) in \(S\), the covering \(G=PK\), flat extensions for \(P\),
and `RegularReturnAt` for this pair. It proves for every
\(f\in I_P(\pi_{s_0})\) that
\[
 J_{s_0}(Q,P) J_{s_0}(P,Q) f
 = r_{s_0}(Q,P)r_{s_0}(P,Q) f .
\]
No division is used. The result applies when either scalar vanishes.
It gives no assertion about evaluating an unnormalized operator at a pole.

## Argument and origin

This is an internal consequence of the dense open identity in
`SameLeviFamily.PlancherelOn` from `SameLeviContinuation`. Extend \(f\)
to a flat family \(F\), evaluate at \(k\in K\), and apply any algebraic
linear functional on the inducing carrier. Expand \(J_s(P,Q)F_s\)
in flat families. Linearity of the return operator and
`HolomorphicEntryAt.test` on each summand give an analytic scalar on
the left. Flatness makes the evaluation of \(F_s\) independent of \(s\)
on \(K\), so the right side is analytic as well. The two continuous
functions agree on a dense open set and therefore at \(s_0\). Linear
functionals separate vectors, and `sections_ext_of_eval_eq` gives equality
of sections by the covering \(G=PK\).
