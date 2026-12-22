# Excluding the exceptional weight by contraction

Fix a shift index \(j\) and write \(E=P.\mathrm{nilradicalCoeffSpace}(j)\),
\(\delta=P.\mathrm{determinantShift}(j)\), and \(H=Q.\mathrm{regularElement}\).
On \(E\), `exceptionalOperator` is the sum \(T=d(H)+\delta(wH)I\),
where \(d\) differentiates left translation and \(wH\) denotes `w.split H`.
For the subspace \(S\) of coefficients having meromorphic moments,
`mem_meromorphicCoeffs_of_exceptional` proves that \(Te\in S\) implies
\(e\in S\). Thus the weight \(-\delta(wH)\) cannot occur as an eigenvalue
of \(d(H)\) on \(E/S\). The measure, unitarity and representative hypotheses
are those used for the constant moments in `ArchimedeanMeromorphicCoefficients`.

This is a consequence of contraction and finite dimensionality. Write \(r\)
for the representative of the Weyl lift, \(a(t)=\exp(tH)\), and let \(C\)
consist of coefficients constant on \(N_Q r\). Right covariance gives
\[
 e(a(t)^{-1} n a(t)r)
 = \exp(t\delta(wH))\,e(a(t)^{-1} n r).
\]
Differentiating the right side replaces \(e\) by \(Te\) in the left side.
When \(Te\in C\), subtracting the value at \(n=1\) therefore gives a
function with zero derivative. Its limit along the natural numbers is zero
by `tendsto_nilradicalLeviConj_regular` and continuity. Evaluating at zero
shows \(e\in C\). Induction gives \(\ker T^m\subseteq C\subseteq S\) for
every \(m\), using the constant moment formula on inverse representatives.

Split stability gives \(T(S)\subseteq S\). Choose \(m\) with
\(T^m S=T^{m+1} S\) by stabilization of images on \(S\).
If \(Te\in S\), some \(y\in S\) satisfies \(T^{m+1}e=T^{m+1}y\).
The kernel inclusion for \(e-y\) finishes the proof.
