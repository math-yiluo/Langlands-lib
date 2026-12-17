# Weighted trace for a scheme with commutative group action

`SchemeTraceStatement` states the scheme case of Ngô, *Le lemme
fondamental pour les algèbres de Lie*, §8.1, pp. 136–138, Proposition
8.1.6, using the geometric description of objects and arrows.
Let \(G\) be a commutative group scheme of finite type acting on a
separated scheme \(X\) of finite type over a finite field \(k\).
Write \(c:G(\bar k)\to\pi_0(G_{\bar k})\) for the component map and
\(\sigma\) for geometric Frobenius. Fix a prime \(\ell\) invertible
in \(k\) and a character \(\kappa\) of this component group with
values in \(\overline{\mathbf Q}_\ell^\times\) such that
\(\kappa(c(\sigma p))=\kappa(c(p))\) for every \(p\).

The groupoid `SchemeTwists` has objects \((x,p)\) with
\(p\cdot\sigma x=x\). An arrow labelled by \(h\in G(\bar k)\) takes
this object to \((h\cdot x,hp(\sigma h)^{-1})\). The statement gives
finiteness up to isomorphism and finite automorphism groups, then
asserts the identity
\[
 |G^0(k)|\sum_{[(x,p)]}
 \frac{\kappa(c(p))}{|\operatorname{Aut}(x,p)|}
 =
 \sum_{i\in\mathbb Z}(-1)^i
 \operatorname{Tr}\bigl(\sigma\mid
 H_c^i(X_{\bar k},\overline{\mathbf Q}_\ell)_{\kappa\circ c}\bigr).
\]
The prefactor counts rational points of the identity component.
Invariance of the character makes the weight constant on each class.

`compactCharacterSpace` intersects the eigenspaces of translation
pullbacks \(T_p^*\) with eigenvalues \(\kappa(c(p))\) over **all**
geometric \(p\). `CharacterOperators` is the type of graded linear
automorphisms of these spaces. The statement gives such a family
and `IsCharacterFrobenius` specifies its values after inclusion into
the ambient groups, using `compactFrobenius`. This records both
stability and invertibility of the restriction. `characterTrace`
uses the finite-support sum `∑ᶠ` over integer degrees.

The reduction to finite character theory uses `SchemeAverageStatement`
and `GeometricCountStatement`. A lift \(p\) of a component contributes
the trace of \(T_{p^{-1}}^*\sigma\) with coefficient \(\kappa(c(p))\).
By `CompactTranslationStatement` the translations factor through
components. Surjectivity of \(c\) identifies the two intersections
of eigenspaces, indexed by geometric points and by components.
The character projector thus has the required inverse in its
translation term. `GeometricCompactStatement` supplies finite
dimension and finite degree support for the alternating trace.
This file states the formula and defines its cohomological terms.
