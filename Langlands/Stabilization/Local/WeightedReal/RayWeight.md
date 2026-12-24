# Analytic extension along regular lines from compact type limits

`RayWeightStatement` gives a domain criterion for the operator constructed in
`ClosedBlockWeight`. It is an intermediate result for extending the weighted
characters of Waldspurger, *La formule des traces locale tordue*, §§2.7 and
5.4, and Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 1, V.1.2, pp. 468–470. The criterion comes from the uniqueness of the
leading coefficient of a meromorphic germ.

Let the graph of \(W\) on \(D\subseteq V\) be defined by the equations
\(\ell_i y=M_i\ell_i x\) with continuous complex linear component maps
\(\ell_i:V\to H_i\). Assume that the weighted sums of chamber operators
\(B_{i,S}\) converge in operator norm to \(M_i\) through the common
nonvanishing locus of the chamber denominators. This is the limit supplied
by `RegularWeightStatement` for a regular block family.

Fix a direction \(\xi\) in that locus. For a given vector \(x\), suppose
the chamber values \(c_S(t)\) are meromorphic at zero in the real variable
\(t\), with values in \(V\). For each \(i\), require
\(\ell_i c_S(t)=B_{i,S}(t\xi)\ell_i x\) for all chambers and all sufficiently
small nonzero \(t\). The neighborhood may depend on \(i\).

`rayAction` is the sum
\[
  \sum_{S\in\mathcal P} \theta_S(t\xi)^{-1} c_S(t).
\]
Here `GMFamily.theta` evaluates the imaginary parameter \(it\xi\) and uses
the Gram volume of the simple root vectors on the Levi space. The conclusion
is that \(x\in D\), and the sum agrees on a punctured neighborhood with a
real analytic function whose value at zero is \(W x\). In particular the sum
converges in norm to this value. The result concerns one regular line at a
time and does not assert joint analyticity. The meromorphic chamber values
and their agreement with the component operators are hypotheses.
