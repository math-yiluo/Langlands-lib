# Comparing the two Haar volumes

The theorem `exponentialVolumes` proves `ExponentialVolumesStatement` at
its universe parameters. It uses `stabilizerExponential`
(`StabilizerExponentialProof`), `exponentialFactor`
(`Tempered.ExponentialFactorProof`, through `Tempered.ExponentialHaarProof`),
`exponentialHaar` (`Tempered.ExponentialHaarProof`) and
`SplitBC.StabilizerVolume.scaled` (`Tempered.SplitStabilizerVolumeProof`).
Its axioms are `propext`, `Classical.choice` and `Quot.sound`.

The proof first establishes two facts about a single chart
\(e : X \rightharpoonup G\) with \(\rho(e(z))=\exp(i(z))\) on its source and
a compact open additive subgroup \(L\) of \(X\).

* `small_image`. Let \(V\) be a neighborhood of zero and let \(t_n\to 0\).
  Apply `exponentialFactor` with the zero projection to get a neighborhood
  \(W\subseteq e.\mathrm{source}\) of zero such that, for every dilate
  \(B=t L\) contained in \(W\) and every \(x\in B\), the sets
  \(e(x+B)\) and \(e(x)e(B)\) agree. Since \(L\) is compact and scalar
  multiplication is continuous, the generalized tube lemma applied to
  \(\{0\}\times L\) gives a neighborhood \(T\) of \(0\) in \(F\) with
  \(T\cdot L\subseteq V\cap W\). Eventually \(t_n\in T\), so
  \(B_n=t_nL\subseteq V\cap W\). The dilate \(B_n\) is the image of \(L\)
  under the homeomorphism \(y\mapsto t_n y\), hence compact and open. The
  coset identity makes \(e(B_n)\) closed under multiplication, it contains
  \(e(0)=1\), and writing \(1=e(x+(-x))\) as \(e(x)e(y)\) with \(y\in B_n\)
  gives closure under inversion. Thus \(e(B_n)\) is a subgroup. It is open
  because \(e\) is an open map on its source, and compact as a continuous
  image of a compact set.
* `volume`. Let \(m\) be the additive Haar measure on \(X\) normalized by
  \(m(L)=1\). `exponentialHaar` gives \(a>0\) and a neighborhood \(W\) of
  zero such that \((a\mu)(e(U))=m(U)\) for every compact open
  \(U\subseteq W\). The constant \(a\) depends only on \(\mu\), \(m\) and
  the chart, not on a sequence or on \(V\). For each neighborhood \(V\) and
  each \(t_n\to0\), `small_image` applied to \(V\cap W\) shows that eventually
  \(t_nL\subseteq V\), the set \(K_n=e(t_nL)\) is a compact open subgroup,
  and \((a\mu)(K_n)=m(t_nL)\). Finally `SplitBC.StabilizerVolume.scaled`
  evaluates \(m(t_nL)=r(t_n)^{\dim X}\), where \(r\) is `dilationRadius`.

For the theorem, let \(C=\ker d\) and pull \(L\) back to
\(M=L\cap C\) along the inclusion of \(C\) in \(Y\). This inclusion is a
closed embedding, because \(C\) is a finite dimensional, hence complete,
subspace, so \(M\) is a compact open subgroup of \(C\).
`stabilizerExponential` provides an open neighborhood \(V\) of zero inside
\(e.\mathrm{source}\) on which \(e(z)\in H\) exactly when \(z\in C\), and a
chart \(f : C \rightharpoonup H\) with source \(V\cap C\), \(f(0)=1\) and
\(f(z)=e(z)\) on its source. Composing \(\rho\) with the inclusion of \(H\)
and \(i\) with that of \(C\) gives \(\rho(f(z))=\exp(i(z))\) on the source of
\(f\), and the composite of \(i\) with the inclusion is again an embedding.

Apply `volume` to \((\mu, e, L)\) with the neighborhood \(V\), obtaining
\(a\), and to \((\nu, f, M)\) with the source of \(f\), obtaining \(b\).
Both constants are fixed before the sequence is given. For a sequence
\(t_n\to0\), eventually both conclusions hold: \(t_nL\subseteq V\), the
set \(K_n=e(t_nL)\) is a compact open subgroup with
\((a\mu)(K_n)=r(t_n)^{\dim Y}\), and \(J_n=f(t_nM)\) satisfies
\((b\nu)(J_n)=r(t_n)^{\dim C}\). It remains to identify
\(\{h\in H : h\in K_n\}\) with \(J_n\). If \(h=e(z)\) with \(z\in t_nL\),
then \(z\in V\) and \(e(z)\in H\), so \(z\in C\), hence \(z\in t_nM\) and
\(h=f(z)\). Conversely, for \(z\in t_nM\) the point \(f(z)=e(z)\) lies in
\(H\) and in \(K_n\). Hence the second volume is that of
\(H\cap K_n\), as the statement requires.
