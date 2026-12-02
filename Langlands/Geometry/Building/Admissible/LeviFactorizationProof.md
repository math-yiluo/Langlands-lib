# Proof of factorization through the centralizer of the split component

This module proves the factorization of admissible embeddings through
\(M=Z_H(A_G)\) for the buildings of a valid KP assignment. The target is
`Langlands.Geometry.Building.AdmissibleLeviFactorizationStatement`, proved by
`Langlands.Geometry.Building.admissibleLeviFactorization`. The result is from
Kaletha–Prasad, *Bruhat–Tits Theory: A New Approach* (2023), Proposition
14.3.1, printed p. 496 (PDF p. 527). The central-coordinate calculation
implements Lemma 14.3.2 and the apartment comparison uses the properties of
Levi embeddings described in §9.7.5.

The validity hypotheses give affine apartment splittings, injectivity of the
apartment charts, and an apartment through each pair of reduced points.
`IsAdmissibleMap.enlarged` lifts a reduced admissible map by adjoining the
linear central-factor map. The theorem `admissibleComposition` applied to the
two inclusions gives the first claim.

For existence in the second claim, `exists_isAdmissibleEnlargedMap_torusCentralizer`
constructs an admissible Levi embedding. Its chart maps are bijective, and
any pair of source points lies in a common chart, giving injectivity.
The torus of each ambient target chart of the given map contains \(A_G\).
It therefore factors through \(M\), and the Levi embedding covers the entire
corresponding enlarged apartment. The given map pulls back to an admissible
map into the enlarged Levi building.

The source splitting's split central torus maps centrally into \(M\) because
it factors through \(A_G\). The reduced coordinate of the pullback therefore
descends to a reduced admissible map. Its central coordinate is
`centralFactorMap eM` plus the constant value at a point of the zero
section. Precomposing the Levi embedding with that central translation
absorbs the constant and gives the required product formula.

For uniqueness, any second admissible Levi embedding differs by a central
translation on the Levi building, by
`IsAdmissibleEnlargedMap.exists_eq_comp_centralTranslate`. Evaluating the two
factorizations on the zero section and using injectivity shows that the
translation is zero and that the two reduced maps agree at every point.

Source ID `kaletha-prasad-2023-bruhat-tits-new-approach`, SHA-256
`05ad9a284a2577b34d1a270228b74dfb28f520561ae7772d8f38dddb78938732`.
See Fact 14.0.2 (printed p. 490 / PDF p. 521), Lemma 14.2.1 (printed p. 495 /
PDF p. 526), Proposition 14.3.1 and Lemma 14.3.2 (printed pp. 496–497 /
PDF pp. 527–528), and §9.7.5 (printed pp. 371–372 / PDF pp. 402–403).
