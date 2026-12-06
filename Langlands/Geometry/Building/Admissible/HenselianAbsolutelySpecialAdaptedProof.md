# Closest-point adaptedness from absolute specialness

The theorem `Langlands.Geometry.Building.henselianAbsolutelySpecialAdapted`
proves `Langlands.Geometry.Building.HenselianAbsolutelySpecialAdaptedStatement`.
It gives the closest-point form of KP Proposition 14.8.4 over
\(K = F^{\mathrm{ur}}\) for an absolutely special source point.

## Proof

Absolute specialness applies to each member of the chosen quasi-split
scalar-extension family. For the identity extension, the first part of
`quasiSplitScalarExtensionComparison` reflects the specialness of the
image back to the source point.

For the given finite Galois extension \(\ell/K\), the supplied normalized
valuation and the family valuation both extend the base valuation by
a power. Galois invariance and the product formula for the norm show, for
each of the two valuations, that \(a\in\ell\) has value at most one exactly
when \(\mathrm{N}_{\ell/K}(a)\) has base value at most one. The two
surjective integer-valued valuations are therefore equal. Evaluating the
two power laws at a base element of value `WithZero.exp 1` also identifies
their ramification indices.

The factorization of the maximal split torus through \(T\) exhibits \(T\)
as a second representative of its centralizer. Base change of the
representing isomorphism carries the split part chosen for the family
member into \(T_\ell\) with the same inclusion into \(G_\ell\). Maximal
splitness makes this map an isomorphism of the two chart tori.

After these identifications, the second part of
`quasiSplitScalarExtensionComparison` identifies the supplied embedding
\(\theta_G\) with the family embedding followed by `buildingComparison`.
The lemma `isSpecialPoint_buildingComparison_iff` transfers specialness of
the family image to \(\theta_G x\). With both specialness premises,
`henselianAdapted` applies to the supplied stabilizer inclusion. It gives
the unique closest reduced point in the target building over \(K\) and
adaptedness for all central coordinates at that point.

## Source

Kaletha–Prasad, *Bruhat–Tits Theory: A New Approach* (2023),
`kaletha-prasad-2023-bruhat-tits-new-approach`, SHA-256
`05ad9a284a2577b34d1a270228b74dfb28f520561ae7772d8f38dddb78938732`.
The scalar-extension map is in §7.9.2, p. 275 (PDF p. 306), and absolute
specialness is in Definition 7.11.1(2), p. 278 (PDF p. 309). Proposition
14.8.4 and its proof are on p. 508 (PDF p. 539). The proof there applies
Lemma 14.8.2 over the splitting field and Lemma 14.8.3 to the closest
point. Here `henselianAdapted` supplies those steps in the two-specialness
form of the proposition.
