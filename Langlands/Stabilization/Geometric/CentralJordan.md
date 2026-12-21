# Central Jordan decomposition and the elliptic forms

The sources are James Arthur, *A stable trace formula I. General expansions*
(`arthur-stable-trace-formula-I`), §1, (1.3), and §8, (8.8)–(8.9), and *A
stable trace formula III. Proof of the main theorems*
(`arthur-stable-trace-formula-III`), §2, pp. 16–18 (the proof of Lemma 2.1).

## The central Jordan decomposition

In STF I, p. 19, Arthur assumes that every element \(\gamma\) of the basis
\(\Gamma(G^Z_V,\zeta_V)\) is built in the natural way from its semisimple
part \(c\) and from an element \(\alpha\) of a fixed basis of unipotent
distributions on the centralizer \(G_{c,V}\). This gives the formal Jordan
decomposition \(\gamma=c\alpha\) of (1.3). When the semisimple part is
central, \(G_{c,V}=G_V\), and \(c\alpha\) is the translate of the unipotent
distribution \(\alpha\) by \(c\). The proof of Lemma 2.1 of STF III uses this
case with \(c=z\) in Arthur's group
\(Z(G)^-_{V,o}=Z(G)_{V,o}Z_V/Z_V\) (STF III, p. 16). Then
\[
f_G(z\alpha)=(f_z)_G(\alpha),\qquad f_z(x)=f(zx).
\]

`DistributionBasis.CentralJordan D Q hT` records this structure for a
distribution basis `D` at \(V\), the centre `Q` of \(G\) and a test space
stable under the central translates (`hT`, from
`Langlands.Stabilization.Geometric.KGroupCentreHeight`). The index group
`GlobalCentre.BoundedQuotient` and the translate
`GlobalCentre.classTranslate` are in
`Langlands.Stabilization.Geometric.CentralTranslates`.

- `translate z α` is the basis element \(z\alpha\) of the invariant basis
  `D.Γ`, for \(\alpha\) in the unipotent part `D.Γunip`. The field
  `invariant_translate` gives \(f_G(z\alpha)=(f_z)_G(\alpha)\), where
  \(f_z\) is `Q.classTranslate T hT z f`.
- `translateE z β` is the element \(z\beta\) of the extended endoscopic
  basis `D.ΔE`, for \(\beta\) in its unipotent part `D.ΔEunip` (from
  `Langlands.Stabilization.Geometric.UnipotentCoefficients`). The field
  `endoscopic_translateE` gives \(f^{\mathcal E}_G(z\beta)=
  (f_z)^{\mathcal E}_G(\beta)\).
- `translate_injective` and `translateE_injective` say that distinct pairs
  \((z,\alpha)\) give distinct elements. For the natural construction this
  holds because the semisimple part of \(z\alpha\) is the image of \(z\) in
  \(G_V/Z_V\), and \(Z(G)^-_{V,o}\) acts on \(G_V/Z_V\) without kernel.

The predicates `J.IsCentral γ` and `J.IsCentralE δ` say that an element is
of the form \(z\alpha\) or \(z\beta\). This is Arthur's condition that the
semisimple part is central, with the central element taken in
\(Z(G)_{V,o}\). A basis element can have a central semisimple part that does
not come from a rational point bounded outside \(V\). Such an element does
not satisfy `IsCentral`.

## The elliptic forms

For an unramified product `P` with single-index convention `I`, a
coefficient family `C` at \(S\) and a coefficient family `CV` at \(V\), whose
extended elliptic sets are \(\Gamma^{\mathcal E}_{\rm ell}(G,V,\zeta)\) and
\(\Delta^{\mathcal E}_{\rm ell}(G,V,\zeta)\):

- `Indexed.endoscopicEllipticForm I C CV u f` is the expansion (8.8)
  \[
  I^{\mathcal E}_{\rm ell}(f,S)=\sum_{\gamma\in\Gamma^{\mathcal E}_{\rm ell}(G,V,\zeta)}
  a^{G,\mathcal E}_{\rm ell}(\gamma,S)f_G(\gamma),
  \]
  with the coefficients `Indexed.aEndEllS` of (8.6).
- `Indexed.stableEllipticForm I C CV h u f` is, for quasisplit \(G\), the
  expansion (8.9)
  \[
  S^G_{\rm ell}(f,S)=\sum_{\delta\in\Delta^{\mathcal E}_{\rm ell}(G,V,\zeta)}
  b^G_{\rm ell}(\delta,S)f^{\mathcal E}_G(\delta),
  \]
  with the coefficients `Indexed.bEllS` of (8.7).

Arthur defines \(I^{\mathcal E}_{\rm ell}(f,S)\) and \(S^G_{\rm ell}(f,S)\)
inductively, and (8.8), (8.9) are expansions he derives from that definition.
Here the two forms are defined by these expansions. This is the same
convention as for the unipotent forms (2.2) and (2.3) in
`Langlands.Stabilization.Geometric.UnipotentCoefficients`. The invariant form
(8.5), `Indexed.ellipticForm`, is in
`Langlands.Stabilization.Geometric.UnramifiedEllipticCoefficients`. The sums
are `finsum`s, so they are zero when infinitely many terms are nonzero.
Arthur's sums are finite, but finiteness is not proved here.
