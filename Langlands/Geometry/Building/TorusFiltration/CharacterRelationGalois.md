# Galois conjugation and the geometric character relation

Let \(F\) be a nonarchimedean local field, \(K=F^{\mathrm{ur}}\) the
maximal unramified extension `inertiaFixedField F` in
\(\Omega=F^{\mathrm{sep}}\) (`SeparableClosure F`), and \(S\) a
commutative group scheme over \(F\) with affine structure morphism, with
base change \(T=S_K\) (`torusUnramifiedBaseChange F S`). The relation
`TorusMoyPrasadCharacterRelation F T s g X` of the module
`GeometricTorusDifference` says that for every character \(\chi\) of
\(T_\Omega\) the element \(\chi(g)-1-d\chi(X)\) of \(\Omega\) has
normalized valuation at least \(s\), for a point \(g\in T(K)\) and a
tangent vector \(X\in\operatorname{Lie}(T)\).

`TorusMoyPrasadCharacterRelation.galois` proves that the relation is
preserved by \(\sigma\in\operatorname{Gal}(K/F)\): if it holds for
\((g,X)\), it holds for \((\sigma g,\sigma X)\) at the same depth, where
\(\sigma g\) is `rationalConjugate F K S.toGrp σ g` and \(\sigma X\) is the
semilinear action `Lie.baseChangeGaloisEquiv F K S.toGrp σ` on the Lie
algebra, read through `GenericLie.equiv`.

`torusMoyPrasadCharacterRelationGalois` proves the proposition
`TorusMoyPrasadCharacterRelationGaloisStatement` of the module
`CharacterRelationGaloisStatement` by applying
`TorusMoyPrasadCharacterRelation.galois` to its data.

## Proof

Let \(\tau=\)`σ.liftNormal Ω` be the extension of \(\sigma\) to an
automorphism of \(\Omega/F\); `AlgEquiv.liftNormal_commutes` gives
\(\tau(x)=\sigma(x)\) for \(x\in K\). Fix a character \(\chi\) of
\(T_\Omega\). The theorem
`GaloisPointComparison.exists_characterValue_galois` (module
`GaloisTowerCharacterValue`), applied to the tower \(F\subseteq
K\subseteq\Omega\), gives a character \(\chi'\) of \(T_\Omega\) with
\(\chi(\sigma g)=\tau(\chi'(g))\) and \(d\chi(\sigma X)=\tau(d\chi'(X))\),
both sides read at the extensions of the points and tangent vectors to
\(\Omega\).

The private lemmas `pointValue_galois` and `tangentValue_galois` restate
these two equalities in terms of `torusGeometricPoint` and
`torusGeometricTangent`; both are definitional unfoldings. The private
lemma `depth_of_conjugate` shows that from \(a=\tau a'\), \(b=\tau b'\) and
\(\nu(a'-1-b')\ge s\) follows \(\nu(a-1-b)\ge s\): rewriting gives
\(a-1-b=\tau(a'-1-b')\), and the normalized valuation `ν` of \(\Omega\) is
invariant under \(\tau\) (`algebraicExtensionAddValuation_invariant`). The
relation for \((g,X)\) at the character \(\chi'\) supplies the hypothesis.

The existential is destructured with `Exists.elim` and the projections
`.1`, `.2`, and the tangent equality is applied to the explicit vector
`GenericLie.equiv O T.toGrp X`, to keep elaboration small.

## Source

Kaletha–Prasad, *Bruhat–Tits Theory: A New Approach* (2023), proof of
Theorem 13.5.1 (printed p. 476), use that the isomorphism of Proposition
B.6.9 (printed pp. 673–675) over \(F^{\mathrm{ur}}\) is
\(\operatorname{Gal}(F^{\mathrm{ur}}/F)\)-equivariant. The first-order
character relation describes that isomorphism on induced tori (module
`GeometricTorusDifference`), and its Galois invariance, proved here, is the
input for the equivariance. The formulation through the relation is
internal to this Library, and the proof above does not follow the source:
it derives the invariance from the comparison of character values in a
tower of base changes.

Source: `kaletha-prasad-2023-bruhat-tits-new-approach`, SHA-256
`05ad9a284a2577b34d1a270228b74dfb28f520561ae7772d8f38dddb78938732`,
Proposition B.6.9 and its proof (printed pp. 673–675) and the proof of
Theorem 13.5.1 (printed p. 476).
