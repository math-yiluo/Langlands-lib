# Central projection at a finite place

In *A stable trace formula III*, §7, Lemma 7.1, p. 95, Arthur uses the
surjectivity of the projection from ordinary Hecke tests to tests with
prescribed central character. `CentralProjectionStatement` states this
part of the second reduction for a locally compact, Hausdorff, totally
disconnected topological group \(G\). The closed central subgroup \(Z\)
has its subgroup topology, Borel sets and a chosen Haar measure \(dz\).
Its normality is explicit for the quotient group construction.

For a locally constant unitary character \(\omega\) of \(Z\), the map
`Langlands.Hecke.CentralCharacterTest.average` is
\[
  P_\omega F(x)=\int_Z \omega(z)F(zx)\,dz .
\]
Thus the translated test uses \(zx\), and the character in the integrand
is \(\omega\). The target consists of locally constant functions \(f\) with
\(f(zx)=\omega(z)^{-1}f(x)\) and compact support modulo \(Z\).
There is no normalization of the total mass of \(Z\).

For every such \(f\) the statement asks for a locally constant compactly
supported \(F\) on \(G\) with \(P_\omega F=f\). It adds two support properties.
Writing \(q:G\to G/Z\) for the quotient map and using the nonzero set as
support, they are
\[
  \operatorname{supp}F\subseteq\operatorname{supp}f,\qquad
  q(\operatorname{supp}F)=q(\operatorname{supp}f).
\]
The strengthening comes from multiplying \(f\) by a compact cutoff
normalized to have integral one on every central coset meeting its support.
The projection itself gives the reverse inclusion of projected supports.

This is a local assertion about tests. It uses no stabilization or induction
hypotheses. The comparison of distributions and the measure ratios in
(7.1)–(7.3) on p. 96 are separate assertions.
