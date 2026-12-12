# Energy identity with a time-dependent weight

For the wave in `SumOfSquaresWave`, write \(u\) for the displacement,
\(v=u'\) for the velocity and \(J\) for the inclusion of the joint graph.
Given a bounded weight \(M(t)\), `localizedEnergy` is the sum of the
quadratic pairings with \(M(t)\) on \(Jv\), on all \(X_i u\), and on \(Ju\).

Suppose the weighted velocity has a graph representative \(w\) satisfying
\(Jw=MJv\) and \(X_iw=MX_iv+C_iJv\). Differentiate the three terms of
the energy. For a symmetric weight the two cross terms from differentiating
each quadratic pairing are equal. Testing the weak wave equation against
\(w\) then cancels the terms involving both \(X_iv\) and \(X_iu\).
The derivative is the energy with weight \(M'\) plus
\[
2b\,\operatorname{Re}\langle MJv,Ju\rangle
-2\sum_i\operatorname{Re}\langle C_iJv,X_iu\rangle .
\]

If \(M\) is positive, positivity at \(Jv\pm Ju\) bounds the absolute value
of the first term by \(|b|\) times the energy. If \(M'=-N\) and the energy
with weight \(N\) bounds the absolute value of the second term, the
energy \(E\) satisfies \(E'\leq |b|E\). Multiplication by
\(\exp(-|b|t)\) gives a nonincreasing function for \(t\geq 0\).
The weighted energy therefore vanishes for all nonnegative times when
it vanishes initially.
