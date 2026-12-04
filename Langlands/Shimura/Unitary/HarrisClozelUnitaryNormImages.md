# Rational unitary points are twisted norms in the division algebra

Let \(F/E\) be a CM extension of number fields (\(E\) totally real, \(F\) totally
complex and quadratic over \(E\)), \(A\) a division algebra over \(F\) and \(\sigma\) an
involution of the second kind (`SecondKindInvolution E F A`). Write \(s\) for its
underlying involution. The twisted norm of a unit \(\delta\) is
\(\delta\,s(\delta)^{-1}\) (`AlgebraInvolution.twistedNorm`).

`IsRationalTwistedNorm σ a` says that \(a\in A^\times\) is the twisted norm of some unit
of \(A\).

`isRationalTwistedNorm_unitary` proves that every unitary unit \(g\), that is
\(g\,s(g)=1\), is a rational twisted norm. It suffices to find a unit \(\delta\) with
\(\delta=g\,s(\delta)\).

- If \(g\ne-1\), then \(\delta=1+g\) is nonzero, hence a unit since \(A\) is a division
  ring. It satisfies \(g\,s(1+g)=g+g\,g^{-1}=1+g\).
- If \(g=-1\), choose \(x\in F\) moved by the CM conjugation, which exists because
  `cmConjugation E F` is not the identity (`cmConjugation_ne_one`). Then
  \(\delta=x-\bar x\), viewed in \(A\), is nonzero and \(s(\delta)=-\delta\) because
  \(\sigma\) acts on the centre by the conjugation (`σ.onCenter`). So
  \((-1)\,s(\delta)=\delta\).

## Source

Clozel, *Représentations galoisiennes associées aux représentations automorphes
autoduales de \(\mathrm{GL}(n)\)*, Publ. Math. IHÉS 73 (1991), registered as
`clozel-1991-selfdual-galois`.

- §4.3, printed p. 122, after (4.6): for \(\eta\) in the group \(\hat U(F)=U(F_c)\)
  obtained by base change, the product \(\eta\,\theta(\eta)\) is stably conjugate to an
  element \(\gamma\) of the quasi-split inner form \(U_0\) of \(U\), unique up to stable
  conjugacy. So it represents a stable norm class on \(U_0\), not a class of \(U\).
- §4.4, printed p. 125, (4.15)(ii): for a \(\theta\)-regular element \(\delta\) of the
  twisted group at the place \(v\) whose stable norm class has no representative in
  \(U(F_v)\), the stable twisted orbital integral
  \(O^{\mathrm{st}}_{\delta,\theta}(\varphi_v)\) must vanish. This is the sum (4.14) of
  the ordinary twisted orbital integrals over the twisted conjugacy classes in the
  stable class of \(\delta\), not a single twisted orbital integral.

The lemma here is a different, exact statement at rational points of the division
datum. For each rational unitary point \(g\) it supplies a rational unit \(\delta\) with
the equality \(\delta\,s(\delta)^{-1}=g\) in \(A^\times\). It does not say that every
twisted norm class has a representative in the unitary group: at a compact real
\(U(3)\) factor, a twisted norm can have eigenvalues off the unit circle.
