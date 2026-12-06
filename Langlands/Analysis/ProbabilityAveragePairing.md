# Pairing with an invariant function under probability averaging

Let \(\nu\) be a probability measure on \(H\) and \(\mu\) an s-finite
measure on \(X\). Suppose \(T\colon H\times X\to X\) is measurable
and \(T(h,\cdot)\) preserves \(\mu\) for almost every \(h\).
If \(f(T(h,x))=f(x)\) almost everywhere for the product measure
and \(\overline{b}f\) is integrable, then
\(\overline{\int_H b(T(h,\cdot))\,d\nu(h)}\,f\) is integrable
and has the same integral as \(\overline{b}f\).

`probabilityAveragePairing` derives this formula from Fubini's
theorem and the change of variables for a measure-preserving map.
The map \((h,x)\mapsto (h,T(h,x))\) preserves the product measure
by `MeasurePreserving.skew_product`. Its second coordinate
therefore sends that measure to \(\mu\). Pulling back the
original integrable product and using invariance of \(f\)
gives an integrable function of \((h,x)\). Fubini's theorem
then gives the averaged pairing and allows conjugation and
multiplication by \(f(x)\) to pass through the inner integral.
