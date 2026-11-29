# Bounded pullbacks on clopen affinoid domains

Let \(A\) and \(B\) be presented affinoid algebras over a complete
ultrametric field. A bounded unital ring homomorphism \(f:A\to B\)
induces a continuous map of spectra. Suppose this map sends a clopen
subset \(D\) of the spectrum of \(B\) into a clopen subset \(C\) of the
spectrum of \(A\). The Weierstrass charts of \(C\) and \(D\) represent
their full affinoid domain algebras.

`boundedClopenPullback` constructs the bounded ring homomorphism from
the algebra of \(C\) to that of \(D\). The structural map into the
algebra of \(D\) sends the image of the idempotent of \(C\) to \(1\).
Indeed, that image is idempotent and takes the value \(1\) throughout
the spectrum of the algebra of \(D\). The localization property of
the chart of \(C\) then gives a ring map that commutes with the two
structural maps. Norm-controlled preimages under the structural map
of \(C\) transfer boundedness from the composite \(A\to B\to\mathcal O(D)\).
Surjectivity of that same structural map gives uniqueness.

`spectralBound_clopen_iff` identifies a bound for the difference
\(f(a)-b\) at every point of \(D\) with the bound for the difference
of the corresponding pullbacks and restrictions on its chart algebra.
The chart spectrum maps onto \(D\), and evaluation commutes with the
restriction square.

The clopen chart and its idempotent localization use the Shilov
idempotent theorem of V. G. Berkovich, *Spectral theory and analytic
geometry over non-Archimedean fields* (1990), Theorem 7.4.1 and
Corollary 7.4.2, printed pp. 135–136 (PDF pp. 149–150). The bound is
the local form of the function test in Berkovich, *Vanishing cycles for
formal schemes* (1994), §6, printed pp. 557–558 (PDF pp. 19–20).
