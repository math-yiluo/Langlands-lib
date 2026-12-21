# The local Levi height in a matching parabolic

`Langlands.Stabilization.Conventions.LocalLeviHeightStatement` compares
`TwistedHeightData.height` and `LocalParabolic.height` over a
nonarchimedean local field \(F\) with residue cardinality \(q\).
Arthur's adelic character identity gives a logarithm on taking the
contribution of one place. Mœglin–Waldspurger use the same local logarithm
and project by restriction to invariant characters. The factor \(\log q\)
below converts the auxiliary **valuation** coordinates of `LocalParabolic`
to this common logarithmic convention.

Let \(G,M\) be connected reductive with affine total spaces. Use twisted
height data `D` for \(M\) in \(G\), with the rational point maps of
\(i:M\to G\) and \(\delta:M\simeq M\) giving the embedding and the
automorphism \(\theta\) in `D`. The first assertion identifies the
algebraic fixed characters with those used by `D`. A rational character
\(\chi\) satisfies \(\delta^*\chi=\chi\) exactly when
\(\chi(\theta m)=\chi(m)\) for all \(m\in M(F)\).

For a chamber \(C\), let \(P\) be a `LocalParabolic` over the same compact
level, with Levi map \(i\). The condition `matchesUnipotent` asks for a
unipotent group \(U\) mapping into \(P\) such that the image of \(U(F)\)
in \(G(F)\) contains `D.N C`. For every \(g\in G(F)\) the assertion is
\[
 H_C(g)=(\log q)\,\mathrm{project}\bigl(H_P^{\mathrm{val}}(g)\bigr),
 \qquad
 \langle\chi,H_C(g)\rangle=(\log q)\,H_P^{\mathrm{val}}(g)(\chi)
\]
for fixed \(\chi\), where
\(H_P^{\mathrm{val}}(u i(m)k)(\chi)=-\operatorname{val}_F\chi(m)\)
for \(u\in N_C\) and \(k\) in the compact level. At \(\delta=1\) the
pairing formula holds for every rational character of \(M\).

For a root set \(R\) and Levi flat \(a\), suppose the chambers are in
bijection with a list `L` of local parabolics satisfying this condition
in every chamber. Put \(V=\texttt{relativeSpace}\ R\ a\). If the negative
twisted heights form a positive orthogonal set at \(g\), then the complex
weight `twistedWeight` equals the image in \(\mathbb C\) of
\[
  (\log q)^{\dim_{\mathbb R} V}
  \operatorname{vol}_V\operatorname{conv}
  \bigl\{\operatorname{pr}_V(-\mathrm{project}\,
                    H_P^{\mathrm{val}}(g)) : P\in L\bigr\}.
\]
Both sides use the same Euclidean structure. The list and the matching
are hypotheses. In particular, the formula makes no assertion that
all ordinary parabolics occur for a nontrivial twist.

## Sources

* Arthur, *The Endoscopic Classification of Representations*, §3.1,
  pp. 121–122, adelic character identity and its application to \(M\).
  `arthur-2013-endoscopic-classification`, SHA-256
  `a6a625b1141e05d401b423d04709a5d72c638d4e452c87b98796750a05bf9c6d`.
* Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue* I,
  II.1.2 pp. 185–186 (weight) and II.1.6 p. 197 (ordinary and twisted
  logarithms, applied to \(M\)).
  `moeglin-waldspurger-2016-twisted-stabilization-1`, SHA-256
  `2caeb9f86b89c55698bddaae60350c5dc69407bf9b694284302d0dbc90206f9d`.
* Waldspurger, *À propos du lemme fondamental pondéré tordu*,
  §§2.2–2.3 p. 123, extension to the parabolic and exponential family.
  `waldspurger-2009-twisted-weighted-fl`, SHA-256
  `dd496bd6ad951eae5585496abe3d46ecff353f4ba1888c4400ac5ad39cc9a647`.
* Halleck-Dubé, *The weighted fundamental lemma for non-split groups*,
  §16.1 p. 150, valuation coordinates and convex hull before Remark 16.2.
  `halleck-dube-2611-26750-v1`, SHA-256
  `c02813f2fa918d3256c7032d4e903f56e5612eaf16266b742e95334bff4b4aed`.
