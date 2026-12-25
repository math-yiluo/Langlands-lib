# Identification of the real almost compact quotient

`realInvariantQuotient` proves `RealInvariantQuotientStatement`. This is
the strongly regular part of the construction in Mœglin–Waldspurger,
*Stabilisation de la formule des traces tordue*, vol. 1 (2016), V.1.2,
pp. 468–469, carried out in one real twisted chart. The proof uses the
full twisted stabilizer and the raw integral, with the measures and the
twisting character of `Transfer.Archimedean.SourceData`. It takes two
explicit premises: `Transfer.Archimedean.OrbitalStatement` (absolute
convergence on compact tests), and `OrbitalDensityStatement` at each
strongly regular point.

## The regular orbital integrals

Fix \(p\) in `SimultaneousTransfer.Regular α`, and let \(Z_p\) be its full
twisted stabilizer in \(G(\mathbb R)\). Write
\(u(\dot x)=x^{-1}p\,\alpha(x)\) for the orbit map
`cosetOrbit (rationalTwist α) p le_rfl` on the left quotient
\(Z_p\backslash G(\mathbb R)\), and let \(\nu_p\) be the quotient measure
`(D.orbit p).ν`. The integrand `weightedOrbit` of a function \(f\) is
\(\dot x\mapsto\omega(x)f(u(\dot x))\) when the twisting character
\(\omega\) is trivial on \(Z_p\), and zero otherwise. Its integral
against \(\nu_p\) is `Transfer.twistedOrbitalIntegral`. On compact tests
it is `Transfer.Archimedean.sourceOrbital`, bundled as the linear form
`realSourceForm`. Below, \(O_p\) denotes this integral on every test
where it is used.

## Steps at one regular point

* `realHeight_conj`: the height is constant on twisted conjugacy classes,
  \(H(x^{-1}y\,\alpha(x))=H(y)\). Each character \(\chi_i\) in the family
  is fixed by restriction along \(\alpha\), so
  \(\chi_i(\alpha(x))=\chi_i(x)\). The factors \(\chi_i(x)^{-1}\) and
  \(\chi_i(\alpha(x))\) cancel in \(\log|\chi_i(x^{-1}y\,\alpha(x))|\).
* `weightedOrbit_factor`: the integrand of \(f\) is \(w\cdot(f\circ u)\),
  where \(w\) is the integrand of the constant function \(1\). If
  \(\omega\) does not descend to the quotient, both sides are zero.
* `measurable_realOrbit`: \(u\) is continuous, hence measurable. The
  quotient map is an open quotient map, and
  \(x\mapsto x^{-1}p\,\alpha(x)\) is continuous on \(G(\mathbb R)\).
* `realSource_integrableOn`: \(w\) is integrable on \(u^{-1}(C)\) for every
  compact \(C\subset G(\mathbb R)\). The theorem `exists_height_cutoff_on`
  gives a smooth compactly supported test \(b\) equal to \(1\) on \(C\). The
  source part of `Transfer.Archimedean.OrbitalStatement` makes
  \(w\cdot(b\circ u)\) integrable, and this agrees with \(w\) on
  \(u^{-1}(C)\).
* `continuous_realSource`: the last two items are the hypotheses of
  `OrbitalDensityStatement` for the orbit map \(u\) and the weight \(w\).
  It gives a continuous form \(J\) with \(J(f)=\int w\,(f\circ u)\,d\nu_p\).
  By the factorization, \(J\) is `realSourceForm`. By `realHeight_conj`,
  \(H\circ u\) is the constant \(H(p)\), so the extension clause applies
  with \(A=W=\mathbb R^n\), the smooth height \(H\) and the point \(H(p)\).
  It gives a continuous linear form \(L\) on `almostCompact` that extends
  \(J\) along `includeCompactTest`. For every almost compact test \(f\),
  the integrand is integrable and \(L(f)=O_p(f)\). Finally,
  \[
   O_p\bigl((b\circ H)f\bigr)=b(H(p))\,O_p(f)
  \]
  for every height cutoff \(b\), where \((b\circ H)f\) is
  `cutoffFamily … f b`.

## The vanishing kernel and the closed presentation

Let \(K=\bigcap_p\ker O_p\) be `realSourceKernel`. The main proof derives
four facts from the steps above.

* \(K\) is closed: it is the intersection, over the regular points \(p\),
  of the zero sets of the continuous forms `realSourceForm`.
* Multiplication by \(b\circ H\) (`multiplyByCutoff`) maps \(K\) into
  itself. On a compact test \(g\), this multiplication is the cutoff of the
  almost compact test `includeCompactTest … g`, and the raw integral of
  that test is `realSourceForm … g`. The scaling formula then gives
  \(O_p((b\circ H)g)=b(H(p))\,O_p(g)=0\) for \(g\in K\).
* The theorem `cutoffQuotient` applies to \(K\) with these two facts. It
  shows that `almostCompactKernel` is closed and that `quotientCutoffs` is a
  closed embedding into the product of the compact quotients. It also
  identifies the image with the families \((\phi_b)_b\) such that
  \(M_c\phi_b=M_b\phi_c\).
* An almost compact test \(f\) is in `almostCompactKernel` exactly when
  every cutoff \((b\circ H)f\) is in \(K\). If so, fix \(p\) and use
  `exists_height_cutoff_on` on the singleton \(\{H(p)\}\) to choose \(b\)
  with \(b(H(p))=1\). The scaling formula gives
  \(O_p(f)=O_p((b\circ H)f)=0\). Conversely, if \(O_p(f)=0\) for every
  \(p\), the scaling formula gives \(O_p((b\circ H)f)=0\) for every \(p\)
  and \(b\), so every cutoff is in \(K\).
