# Averaging over Euclidean Clifford monomials

In the Clifford algebra of `realSpinForm m`, write \(E_S\) for the ordered
product of the coordinate vectors indexed by \(S\subseteq\{0,\dots,m-1\}\).
The functional `realCliffordScalar` is the coefficient \(p\) of \(E_\varnothing=1\).
The orthogonal basis pairing of `CliffordEvenCentralizer` gives
\[
 p(\operatorname{rev}(x)y)=\sum_S x_S y_S .
\]
Taking one argument equal to \(1\) shows that reversion preserves \(p\).

For \(x\) fixed by the grade involution, `sum_realClifford_conjugate` proves
\[
 \sum_S\operatorname{rev}(E_S)x E_S = 2^m p(x)1 .
\]
This is a finite averaging identity derived here to compute the trace of
conjugation by a spin element.

Write \(\alpha\) for the grade involution. Anticommutation of perpendicular
vectors and \(e_i^2=1\) show that \(e_i\alpha(E_T)e_i\) has sign
\(\epsilon_i(T)=-1\) if \(i\in T\), and \(+1\) otherwise, relative to \(E_T\).
The proof first moves \(e_i\) across a list of generators, counting occurrences
of \(i\), then extends the formula to each coordinate of a general element.
For even \(x\), the map \(x\mapsto e_i x e_i\) agrees with this reflection
and preserves evenness. Applying it successively along the sorted list of
\(S\) multiplies coordinate \(T\) by \(\prod_{i\in S}\epsilon_i(T)\).
Summing these multipliers gives \(\prod_i(1+\epsilon_i(T))\), which is zero
for nonempty \(T\) and \(2^m\) for \(T=\varnothing\).
