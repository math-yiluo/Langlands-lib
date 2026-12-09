# Weil's theorem for Frobenius of an abelian variety

Let \(A\) be an abelian variety over a finite field \(k\) with \(q\) elements.
The \(q\)-power scheme Frobenius is an endomorphism over \(k\), and `frobenius0`
is its image in \(\operatorname{End}^0(A)=\mathbb Q\otimes_{\mathbb Z}
\operatorname{End}(A)\). `AbelianVarietyFrobeniusWeilStatement` asserts that
every complex root of its minimal polynomial over \(\mathbb Q\) is an
`IsWeilQNumber q`. Each such root is an algebraic integer and all its complex
conjugates have absolute value \(q^{1/2}\), the weight-one condition.
The rational polynomial is fixed under each coefficient embedding into
\(\mathbb C\). Consequently any realization in which the endomorphism acts
with this polynomial as an annihilator has eigenvalues of weight one after
extension along each such embedding.

Mumford gives the absolute values in §21 using positivity of the Rosati
involution. The endomorphism has a monic integral characteristic polynomial
as in §19, and the roots of its minimal polynomial occur among the roots of
that characteristic polynomial.

## Frobenius at points in the trace formula

Over an algebraic closure of \(k\), a point fixed by the lift \(F_j\) of
\(q^j\)-power Frobenius descends to the extension \(k_j\) of degree \(j\).
Its coordinates are fixed by \(a\mapsto a^{q^j}\). On the stalk at that
point, the canonical étale inverse image identification for absolute
Frobenius leaves the inverse of this field automorphism. This is geometric
Frobenius for the \(k_j\)-point.
[Smooth proper purity](../../Geometry/EtaleSmoothProperPurity.md)

For the \(H^1_{\acute et}\) of an abelian-scheme fibre at this point, the
geometric Frobenius action is pullback by the \(q^j\)-power scheme Frobenius
of the fibre. On \(H^1_{\acute et}\) viewed as the linear dual of the rational
Tate module, that pullback acts by precomposition with the covariant Tate
module map of the scheme endomorphism. Weil's theorem over \(k_j\) gives
weight one for \(q^j\) in this realization. This accounts for the local
eigenvalue weights when these fibres supply the coefficients of
`FrobeniusCorrespondenceLefschetzStatement` for the identity correspondence.
In that specialization the formula compares the alternating sum of the
global cohomology traces with the sum of these local traces.
[Frobenius correspondence trace formula](../../Geometry/EtaleFrobeniusCorrespondenceLefschetz.md)

## Sources

- D. Mumford, *Abelian Varieties*, 2nd ed. (1974, 1985 reprint), Tata
  Institute of Fundamental Research Studies in Mathematics 5, Oxford
  University Press. Section 19, printed pp. 180–182, gives the integral
  characteristic polynomial. Section 21, printed p. 192, gives Rosati
  positivity. Application II, printed pp. 203–206, gives the comparison
  of roots and the Frobenius absolute values in Theorem 4.
  `mumford-1974-abelian-varieties-2nd-ed`, SHA-256
  `5ed7f41883ecdf8304c5e9f6543bf22614150502575ebbe1d413c9fd2ceddeb6`.
- P. Deligne, *La conjecture de Weil. II*, Publ. Math. IHÉS 52 (1980),
  §§1.1.7–1.1.8, printed pp. 150–151, for the action of geometric
  Frobenius at a finite-field-valued point. `deligne-1980-weil-ii`, SHA-256
  `99d3c62a83fd9fb41af17d165e4a63d7120a7edf3c5c4a409fa50f2e64b1cd20`.
  [Deligne's article](https://archive.numdam.org/articles/10.1007/BF02684780/)
