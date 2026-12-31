# Evaluation on a highest line

`IsHighest.detected` is a consequence of ordered PBW and a comparison in
two Cartan directions. Let \(f\) have weight \(\delta\) in the sense that
\(f(\pi(t)w)=\delta(t)f(w)\), and suppose its kernel contains no nonzero
cyclic Lie submodule. Let \(v\) have highest weight \(\mu\) for a
real-regular direction \(Y\). Assume that every root negative at \(Y\) is
nonpositive at \(Z\), using real parts, and that
\[
\operatorname{Re}\delta(Z)\leq\operatorname{Re}\mu(Z)
\quad\Longrightarrow\quad
\operatorname{Re}\mu(Y)\leq\operatorname{Re}\delta(Y).
\]

Reverse a sorted weight basis so that `cyclicLieSubmodule_eq_span_negativeWords`
applies. Nonnegative letters preserve the highest line. If \(f\) is nonzero
on a negative word applied to \(v\), `basisWordVector_eigen` identifies its
weight with \(\delta\). The sum of its letters is nonpositive at \(Z\),
so the comparison applies. A nonempty word would give strict decrease at
\(Y\), contradicting the conclusion of the comparison. Thus vanishing on
\(v\) would imply vanishing on the whole cyclic module. It follows that
\(f(v)\ne0\) and \(\mu=\delta\).

`IsHighest.proportional` applies this argument to two highest vectors and
then to their linear combination with zero evaluation. The weak inequality
at \(Z\) permits roots that vanish in that direction.
