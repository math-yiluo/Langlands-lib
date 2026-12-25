# Proof of the finite index formula for a twisted orbit

The theorem `Langlands.Endoscopy.Tempered.componentOrbital` proves
`ComponentOrbitalStatement`. Notation follows the statement:
\(e:L\hookrightarrow G\) is a closed embedding, \(G=\coprod_i e(L)a_i\),
\(C\) and \(D\) are the twisted centralizers of \(\delta\) and
\(e(\delta)\), \(c:C\to D\) is induced by \(e\), and
\(D=\coprod_j b_j c(C)\). The test attached to \(i\) is
\(f_i(x)=f(a_i^{-1}e(x)\theta(a_i))\). The proof gets the formula
directly from the compatibility identities of the quotient measures
(`QuotientIntegration.IsCompatible`) carried by the two
`LeviOrbitMeasure` structures. It applies no general result on orbital
integrals.

## Two public helpers

The namespace `ComponentOrbital` contains two lemmas, also used outside
this file.

* `ComponentOrbital.integral_partition`. Let \(e:X\to Y\) be a measurable
  embedding, \(\mu=e^{*}\nu\) (`Measure.comap`), and let \(a_i:Y\to Y\),
  for \(i\) in a finite type, be measurable embeddings preserving \(\nu\).
  Assume every \(y\) lies in \(a_i(e(X))\) for exactly one \(i\). Then for
  integrable \(f\),
  \(\int_Y f\,d\nu=\sum_i\int_X f(a_i(e(x)))\,d\mu(x)\). The ranges
  \(S_i=a_i(e(X))\) are measurable and pairwise disjoint because the index
  is unique, and they cover \(Y\). So `integral_iUnion_fintype` splits the
  integral. On each piece, measure preservation of \(a_i\) restricted to
  \(S_i\) moves the integral to \(e(X)\) since \(a_i^{-1}(S_i)=e(X)\), and
  `MeasurableEmbedding.map_comap` together with \(\mu=e^{*}\nu\) moves it
  to \(X\).
* `ComponentOrbital.exists_quotient_lift`. Let \(D\le G\) be closed with a
  right-invariant measure \(\eta\) that is finite on compact sets and
  positive on open sets. Every continuous compactly supported \(\varphi\)
  on \(D\backslash G\) is then the \(D\)-average (`quotientAverage`) of a
  continuous compactly supported \(F\) on \(G\). By
  `exists_compactNormalization_of_isMulRightInvariant` there is a
  nonnegative \(\beta\in C_c(G,\mathbb R)\) whose \(D\)-average is \(1\)
  on the topological support of \(\varphi\). Set
  \(F(x)=\varphi(Dx)\beta(x)\). By `quotientAverage_pullback_mul` its
  average is \(\varphi\) times the average of \(\beta\). This product
  equals \(\varphi\) at every point: off the support \(\varphi\)
  vanishes, and on the support the average of \(\beta\) is \(1\).

## The main argument

*Closedness.* Continuity of \(\theta\) makes \(D\) closed in \(G\). The
identity \(\theta e=e\sigma\) and injectivity of \(e\) give
\(C=e^{-1}(D)\), so \(C\) is closed in \(L\). Since
\(D\hookrightarrow G\) composed with \(c\) equals \(e\) composed with
\(C\hookrightarrow L\), the map \(c\) is a closed embedding.

*A lift of the large orbit function.* Let \(\varphi\) be the orbit
function of \(f\) on \(D\backslash G\). It equals \(f\) composed with the
orbit map, which is assumed to be a closed embedding. Hence \(\varphi\)
is continuous with compact support, and `exists_quotient_lift` gives
\(F\in C_c(G)\) with \(D\)-average \(\varphi\) for the measure
`Q.center`.

*The small orbit functions.* Let \(\psi_i\) be the orbit function of
\(f_i\) on \(C\backslash L\). By `twistedConj_mul` and
\(\theta e=e\sigma\), \(\psi_i(Cx)=\varphi(D\,e(x)a_i)\). The value
\(\varphi(D\,e(x)a_i)\) is the integral over \(D\) of
\(y\mapsto F(y\,e(x)a_i)\). Apply `integral_partition` to \(c\), to the
left translations by \(b_j\), which preserve the left-invariant measure
`Q.center`, and to `P.center = Q.center.comap c`. This writes the
integral as \(\sum_j\int_C F(b_j\,e(z)\,e(x)a_i)\,dz\). Hence
\(\psi_i=\sum_j A_C(F\circ v_{ij})\), where \(A_C\) is the
\(C\)-average for `P.center` and \(v_{ij}(x)=b_j\,e(x)\,a_i\). Each
\(v_{ij}\) is a closed embedding, so \(F\circ v_{ij}\) is continuous with
compact support.

*Integration.* Compatibility of `P.quotient` gives integrability of each
average and
\(\int_{C\backslash L}\psi_i=\sum_j\int_L F(v_{ij}(x))\,d\mu(x)\). For
fixed \(j\), `integral_partition` applied to \(e\) and the right
translations by \(a_i\), which preserve \(\nu\), gives
\(\sum_i\int_L F(b_j e(x)a_i)\,d\mu=\int_G F(b_jy)\,d\nu\). This equals
\(\int_G F\,d\nu\) by left invariance of the Haar measure \(\nu\). After
exchanging the two finite sums, the right side of the statement is
\(|J|\int_G F\,d\nu\). Compatibility of `Q.quotient` identifies
\(\int_G F\,d\nu\) with \(\int_{D\backslash G}\varphi\), which is the
twisted orbital integral \(O^\theta_{e(\delta)}(f)\).
