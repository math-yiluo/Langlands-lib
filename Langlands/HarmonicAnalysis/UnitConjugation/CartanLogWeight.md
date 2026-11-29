# Logarithmic weights from small negative powers

`integrableOn_logPower_of_negativePower` bounds the integrability cost of
a logarithmic factor in the Weyl integral. The input is a bounded
nonnegative measurable function on a measurable set of finite measure.
An integrable negative power of the function supplies integrability of
every natural power of one plus the absolute logarithm.

For \(0<x\leq 1\), the proof applies \(\log y\leq y-1\) to
\(y=x^{-\varepsilon/(m+1)}\). Raising the resulting estimate to \(m\)
and using \(y\geq1\) bounds the logarithmic power by a constant times
\(x^{-\varepsilon}\). For \(1<x\leq B\) monotonicity of the logarithm gives
a constant bound. At zero, Lean's real logarithm has value zero.
The combined majorant is a constant multiple of \(1+x^{-\varepsilon}\),
which is integrable on the given set.

This is the elementary log-to-power step in the majorant argument of
Harish-Chandra, *Harmonic Analysis on Reductive \(p\)-adic Groups* (1970),
Part VIII §3, printed pp. 101–103.
