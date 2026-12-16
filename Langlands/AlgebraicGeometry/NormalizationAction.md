# Group actions on the normalization of a reduced curve

In 5.4.2 of B. C. Ngô, *Le lemme fondamental pour les algèbres de Lie*, Publ.
Math. IHÉS 111 (2010), printed p. 95 (source
`ngo-2010-fundamental-lemma-published`, SHA-256
`63ca68fc7eb1cc3797faeec044869838da310248be7332c47a1fd19ffc809309`), the
curve \(\tilde X_{\rho,a}\) carries an action of \(W\rtimes\Theta\), and Ngô
notes that so does its normalization \(\tilde X^\flat_{\rho,a}\). The
connected component \(C_{\tilde a}\) of the normalization, its stabilizer and
its inertia are then compared with monodromy images over the open where the
cameral curve is étale, where the normalization changes nothing. This file
states these two facts for an arbitrary group acting on a Noetherian reduced
scheme. It states them and does not prove them.

## Statement

`NormalizationActionStatement` asserts: let \(\Gamma\) be a group (in any
universe), \(Y\) a Noetherian reduced scheme and \(\xi:Z\to Y\) a
normalization in the sense of `IsCurveNormalization` (module
`Langlands.AlgebraicGeometry.CurveNormalization`: \(\xi\) is finite, \(Z\) is
normal, and \(\xi\) is an isomorphism over a dense open of \(Y\) whose inverse
image is dense in \(Z\)). Then

- for every action \(\rho:\Gamma\to\operatorname{Aut}Y\) there is exactly one
  action \(\rho':\Gamma\to\operatorname{Aut}Z\) for which \(\xi\) is
  equivariant: \(\xi\circ\rho'(g)=\rho(g)\circ\xi\) for all \(g\) (in Lean,
  `(ρ' g).asIso.hom ≫ ξ = ξ ≫ (ρ g).asIso.hom`);
- for every open \(V\subseteq Y\) that is a normal scheme, the restriction
  \(\xi^{-1}(V)\to V\) (`ξ ∣_ V`) is an isomorphism.

## Comparison with the source

Ngô uses both facts without comment. The first follows from the universal
property of the normalization: \(\xi\circ\rho(g)\) maps generic points of
\(Z\) to generic points of \(Y\), so it lifts uniquely through \(\xi\), and
uniqueness of the lifts makes \(g\mapsto\rho'(g)\) a homomorphism. The second
holds because a finite morphism from a reduced scheme to a normal scheme that
is an isomorphism over a dense open with dense inverse image is an
isomorphism. In Ngô's application \(Y=\tilde X_{\rho,a}\),
\(\Gamma=W\rtimes\Theta\), and \(V\) is the inverse image of the open of
\(\bar X\) over which the cameral curve is étale, which is smooth over the
base field and hence normal.
