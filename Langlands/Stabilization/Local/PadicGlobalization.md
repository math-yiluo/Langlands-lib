# Globalizing a twisted class at a finite place

`PadicGlobalization.Statement` is the p-adic cohomological construction
of Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 2, X.9, pp. 1252–1253. It separates the choice of a global field
extension realizing the local data from the extension of the cocycle.

Fix a finite place \(p\) of a number field \(F\) and a finite Galois
extension \(K/F_p\). Let \(\sigma\) be an action of
\(\operatorname{Gal}(K/F_p)\) on the root datum commuting with the
based twist \(\theta\). Write \(A=T/T^{\theta,0}\) and
\(d:A\to T/Z(\widehat G)\) for the map induced by \(1-\theta\).
Take a local cocycle \(x=(u_0,t)\) for `TwistedTerms.terms` on
\(W_{F_p}\) with this action.

There exist a finite abelian extension \(E_0/K\), Galois over \(F_p\),
and a continuous homomorphism
\(\phi:\mathbb C^\times\to(\ker d)^{\operatorname{Gal}(K/F_p)}\)
with the following property. Choose a global Weil map system and a
finite Galois extension \(E/F\) with just one place \(v\) over \(p\).
Suppose \(E_v\) admits an embedding of \(K\) over \(F_p\) extending
to an embedding of \(E_0\). For every local Weil map
\(j:W_{F_p}\to W_F\) in the system, there is a surjection
\[
  \pi:\operatorname{Gal}(E/F)\longrightarrow\operatorname{Gal}(K/F_p)
\]
whose composite with the projection along \(j\) is the given local
Galois quotient. Use the action \(\sigma\circ\pi\) globally.

There is \(s\in\mathbb C\) for which a unique class \(z\) in the
two-term \(H^{1,0}\) of the global Weil group satisfies both conditions
below.

* Its localization along \(j\) has a representative with first
  coordinate \(u_0\) and second coordinate \(t\).
* Its character on the kernel of the projection to
  \(\operatorname{Gal}(E/F)\) is the pullback by `toClasses` of
  \(a\mapsto\phi(\lVert a\rVert_{\mathbb A_E}^{s})\) on idèle classes.

Uniqueness applies to the class for this exponent. Using a single complex power with a
continuous homomorphism \(\phi\) is the fixed-coordinate construction
of `PadicNorm`. Allowing the completion to contain \(E_0\) uses
`PadicSplitting`. This result assumes the stated global realization
and concerns the cohomological step in X.9.
