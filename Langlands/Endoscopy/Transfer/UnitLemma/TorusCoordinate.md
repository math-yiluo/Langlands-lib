# A fixed torus coordinate for a twisted element

`TorusCoordinateStatement` gives the torus calculation in the lemma at
the end of Waldspurger, *L’endoscopie tordue n’est pas si tordue*,
manuscript of 15 May 2006, §5.2, pp. 56–57. It starts after a geometric
conjugation has placed the element in a torus times the twisting
element. The calculation also applies to the ordinary torus by taking
the twisting element and its exponent to be one.

Let \(T\) have a reductive integral model \(M\) over the integers of
the characteristic-zero local field \(F\). Embed \(T(\bar F)\) in
a group by \(j\), and let \(y\) act there by \(\theta\). Suppose
\(y^m=1\) for some positive \(m\) prime to the residue characteristic
\(p\). For every \(t\in T(\bar F)\), the statement supplies \(w,r\)
in that torus with \(\theta(r)=r\) and
\[
 j(t)y=j(w)(j(r)y)j(w)^{-1},\qquad (j(t)y)^m=j(r)^m.
\]
The first element has order prime to \(p\) exactly when \(r\) has
order prime to \(p\) and belongs to the unramified integral subgroup
of \(M\). Here `DiagramTorsion` includes finiteness of the order.
For any Hausdorff group topology on the ambient group, compactness
of the cyclic closure of \(j(t)y\) is equivalent to that for \(j(r)\).
If \(j\) is a closed embedding for the spectral topology on the
geometric torus, this is equivalent to integrality of \(r\) over
the valuation ring of \(\bar F\). The statement assumes the initial
geometric torus position.
