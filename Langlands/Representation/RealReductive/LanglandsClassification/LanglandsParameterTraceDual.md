# Trace duals of Langlands parameters

The trace form on the split part of a parabolic pair is positive
definite. Its map to the real dual has zero kernel and is an isomorphism
by finite dimensionality. The lemma
`ParabolicPair.exists_isTraceDual_of_linearForm` applies its inverse to a
real linear form to obtain a trace dual.

For \(\nu\) in `P.positiveConeTranslate 0`,
`ParabolicPair.positiveLanglandsParameterTraceDual` supplies a trace dual
\(a\) to \(\operatorname{Re}\nu\) with \(\alpha(a)>0\) for every positive
parabolic root \(\alpha\). If \(H_\alpha\) is the trace dual of \(\alpha\),
symmetry of the trace form gives
\(\alpha(a)=B(H_\alpha,a)=B(a,H_\alpha)=\operatorname{Re}\nu(H_\alpha)\).
The last quantity is positive by the defining inequalities of the cone.
