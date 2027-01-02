# Transfer of a finite spectral block

`SpectralPullback.Statement` gives the coefficient calculation of
Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 2, X.3.3, pp. 1160–1161. It starts from the discrete expression
of the proposition (i) and stable matrices as in (ii), on a finite
collection of terms over a nonarchimedean local field of characteristic
zero. It constructs source matrices for the two contributions and
their difference in the lemma on p. 1161.

Fix coordinates \(e\) for the ambient height lattice \(\Lambda\).
The tests \(f,g\) are compact locally constant functions on the
source. At a torus parameter \(s\), `ordinary` sums
\[
 |\mathrm{Stab}|^{-1}\iota\,\overline{T(s,f)}T(s,g),
\]
where each \(T\) is the indicated finite virtual combination of twisted
tempered traces `TemperedOmega.traceAt`. The discrete indexing, the
positive stabilizer orders and the numbers \(\iota\) are supplied.

Each `Target` consists of an elliptic `LocalWeightedDatum` with its
transfer on the orbital quotient, a Levi of its auxiliary target, a
family of linear functionals on the stable Levi quotient parametrized
by \(s\), and a finite coefficient matrix \(b\). Write \(U_i(s,f)\)
for evaluation of the \(i\)-th functional after transfer and normalized
stable restriction. `transferred` sums
\[
 i(\tilde G,G')\sum_{i,j} b_{ij}\overline{U_i(s,f)}U_j(s,g)
\]
with `endoscopicCoefficient` computed from the ambient split centre
action and the target datum.

## Single trace hypotheses

Use a common finite family \(V_j(s,f)\) of functions and a label
\(k_j\in\Lambda\) per index. In the proper Levi application \(V_j\)
is a virtual trace on a constant term and the label is the height
of its chart origin in ambient coordinates. For an ambient block
one can use a constant label.

Each discrete trace must have an expansion
\[
 T(s,f)=p(s)\sum_j d_j V_j(s,f),\qquad |p(s)|=1,
\]
where the fixed coefficients are supported on one label. For a
target, either the stable restriction of every transfer is zero or
each \(U_i\) has such an expansion with a common label and common
unitary factor for that target. The coefficients may depend on \(i\).
The unitary factor allows a change of origin in the twist parameter.

## Conclusion

There are matrices \(a,b'\), independent of both tests and of \(s\),
representing `ordinary` and `transferred` in the functions \(V_j\).
Each matrix and their difference vanish between distinct labels.
When the torus is compact, its measure finite and the \(V_j\) continuous
in \(s\) for each test, the two integrands are integrable and the
difference of their integrals has matrix \(a-b'\).

The assertion assumes the single trace expansions and stable matrices.
It does not classify the discrete representations, assert stability of
an arbitrary virtual trace or give a finiteness theorem for the original
spectral indexing.
