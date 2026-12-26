# From a local cocycle to a global class by the idèle norm

`PadicGlobalization.globalize` proves `PadicGlobalization.Statement`,
the p-adic extension of the two-term cocycle in Mœglin–Waldspurger,
*Stabilisation de la formule des traces tordue*, vol. 2, X.9,
pp. 1252–1253, given the indicated realization of the fields.

Choose geometric reciprocity for \(K\) by `weilReciprocityTheorems`
and apply `PadicSplitting.split` to the class of \(x=(u_0,t)\). This
gives \(E_0,\phi\) and a Galois-equivariant character \(\chi\) of
\(K^\times\) describing \(u_0\) on \(W_K\). In particular \(\phi\)
has Galois-fixed image in the kernel of the differential.

Let \(L=E_v\) be a completion as in the statement. The local Weil map
gives geometric reciprocity for \(L\) and a relative Weil map after
conjugation. Its place is \(v\) by uniqueness. Apply the last part of
`PadicSplitting.split` to \(L\). On \(W_L\) mapped via \(W_K\), the
first coordinate is \(\phi\) applied to an unramified character of
\(L^\times\) evaluated at inverse reciprocity. `completion_character`
transports this character to the completion topology. The equivalence
of valuations identifies the integral unit condition in both descriptions.

The lemma `direct` handles the choices of algebraic closures in the
Weil maps. By `FiniteGaloisTower.extensionWeilMap_comp` the composite
\(W_L\to W_K\to W_{F_p}\) is the direct map conjugated by an element
of the absolute Galois group of \(F_p\). Undo this conjugation on
\(W_K\) by `finiteGaloisAbsoluteConjugation`. In particular the direct
image also lies in the kernel of the quotient to \(\operatorname{Gal}(K/F_p)\).
By `reciprocityUnits_finiteGaloisAbsoluteConjugation`, conjugation
acts on the reciprocity value by the restriction to \(K\).
Equivariance of \(\chi\) and fixedness of the values in the image of
\(\phi\) therefore give the same character formula for the direct map.

Write \(q\) for the projection from \(W_{F_p}\) through \(j\) to
\(\operatorname{Gal}(E/F)\). Its kernel is the image of the direct map
by `RelativeWeilGroup.ker_projection_comp_eq`, since conjugating the
relative map preserves this kernel. The map \(q\) is surjective by
`WeilLocalization.projection_onto`. Thus the quotient onto
\(\operatorname{Gal}(K/F_p)\) factors through \(q\), giving the
surjection \(\pi\). The cocycle laws for the action through \(\pi\)
follow by this equality, leaving \(u_0\) and \(t\) unchanged.

Finally apply `NormPowerExtension.globalize` with a single coordinate,
indexed by the one-element type. The character formula for the direct
map supplies its local hypothesis. Evaluation at the sole index gives
the complex exponent and the unique global class for the prescribed
localization and norm character.
