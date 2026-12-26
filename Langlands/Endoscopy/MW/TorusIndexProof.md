# Characters of the image lattice

`Langlands.Endoscopy.MW.torusIndex` proves `TorusIndexStatement`. Write
\(R=dX\), \(d_R=d|_R\), and \(D\chi=\chi\circ d\).

For \(d=1-\theta\) with \(\theta^n=1\), suppose \(y=x-\theta x\)
belongs to \(\ker d\). Then \(\theta y=y\), so induction gives
\(\theta^k x=x-ky\) for all \(k\). In particular \(ny=0\).
Choosing \(n>0\) and using torsion freeness proves injectivity of
\(d_R\).

Now assume just this injectivity. Given a character \(\chi\) of \(X\),
extend \(\chi|_R\) along the injection \(d:R\to X\) to a character
\(\psi\) of \(X\). Existence follows from divisibility of
\(\mathbb C^\times\) via `Topology.exists_complex_character_extension`.
The quotient \(\chi/D\psi\) kills \(R\), so it is in \(\ker D\)
and represents the same class as \(\chi\) modulo \(D(T)\).

To identify the kernel of the comparison map, use the surjection
\[
 p:X\to R/dR,\qquad x\mapsto dx\bmod dR.
\]
Every character pulled back by \(p\) kills \(R\). Extending its
character on \(R\) along \(R\hookrightarrow X\) shows that the pullback
is in \(D(T)\). Conversely if \(\chi=D\alpha\) kills \(R\), then
\(dx=dr\) with \(r\in R\) gives \(\chi(x)=\chi(r)=1\).
Thus \(\chi\) kills \(\ker p\) and factors uniquely through \(p\).
These constructions give `TorusIndex.kernelEquiv`.

Finally \(d_R\) identifies \(R\) with \(dR\), so \(R/dR\) is finite.
Its complex character group has the same order. Applying
`Submodule.natAbs_det_equiv` to that identification gives the order as
the absolute value of the integral determinant. `LinearMap.det_baseChange`
gives the stated real determinant.
