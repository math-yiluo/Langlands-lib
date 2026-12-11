# The trace of the compact-picture kernel

`globalTestFunction_restrictToZeroGroup` views a covariant test on \(G\) as
a smooth compactly supported test on \(^{0}G\), with the exponential charts
of `RealReductiveGroup.zeroReductive`. This is the restriction to \(^{0}G\)
as a function.

For finite-dimensional inducing coefficients, the integrated induced action
of each continuous compactly supported weight is Hilbert–Schmidt.
Dixmier–Malliavin factorization and the Hilbert–Schmidt product theorem then
give trace class for the smooth slice tests.

For unitary inducing coefficients, the full kernel operator \(A_f\) satisfies
\(c A_f=J T_f Q\) for the Haar scalar \(c>0\). Rectangular trace cyclicity and
\(QJ=1\) give trace class of \(A_f\) and
\(\operatorname{tr}(T_f)=c\operatorname{tr}(A_f)\). The finite-dimensional
kernel trace theorem gives

\[
\operatorname{tr}(T_f)=c\int_K \operatorname{tr}\bigl(B_f(k,k)\bigr)\,dk .
\]

The diagonal trace is integrable. The Haar scalar is fixed by the choice of
measures and works for every covariant test.
`exists_pos_map_and_hasTraceOn_inducedCompactPictureKernel` identifies it
by the forward Haar pushforward for \((z,n,k)\mapsto znk\).
