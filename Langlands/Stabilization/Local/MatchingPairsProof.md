# Proof of finiteness and separation for matching pairs

The theorem `Langlands.Stabilization.Local.MatchingPairs.matching` proves
`Langlands.Stabilization.Local.MatchingPairs.Statement`, the
torus-coordinate comparison of Mœglin–Waldspurger, *Stabilisation de la
formule des traces tordue*, vol. 2, X.7.5–X.7.6, pp. 1234–1237. It uses
`MatrixParameter.parameter` from
`Langlands.Stabilization.Local.MatrixParameterProof`,
`PairFiniteness.finiteness` from
`Langlands.Stabilization.Local.PairFinitenessProof`, and
`EllipticFiniteness.finiteness`, which the latter module imports.

## Parameters

Apply `MatrixParameter.parameter` to each marked pair \(p\), with the
marking matrix `B.k p` and the coordinates `C p`. It gives a cocycle with
the prescribed first coordinate and torus class, aligned with the pair,
whose restriction to the splitting kernel takes values in \(\widehat U\)
and has image `b` under \(1-\theta\) followed by the torus embedding.
The first property makes its class a parameter \(P_p\) in
`SplittingFiniteness.Parameter`. Alignment is the hypothesis of
`PairFiniteness.finiteness`, which therefore applies to
\(p\mapsto P_p\); in particular this map is injective.

## Characters on idèle classes

Restrict the codomain of the continuous character of \(P_p\) on the
splitting kernel to \(\widehat U\) with its subspace topology (`toU`).
`WeilAbelianization.descend` gives a continuous character `onClasses` on
the idèle classes of \(E\) whose pullback is this restricted character
(`onClasses_apply`); this is \(\chi_p\). Pullback therefore gives the
first coordinate on the splitting kernel, and the matrix identity for
`b` is the last property above.

Hence the component of \(\chi_p\) at \(t\in E_v^\times\) is the sharp
value of \(P_p\) at **any** element \(w\) of the splitting kernel over
the idèle class of \(t\) (`local_value`). By `DualTwist.sharp_injective`,
this component is trivial exactly when the first coordinate of \(P_p\)
at \(w\) is trivial (`local_trivial`). The coset description
`Coordinates.fibre` at the identity torus element turns this into the
stated membership test of the conjugated reference lift in the
endoscopic subgroup.

## Finiteness under ellipticity

If there is no pair the set is empty. Otherwise fix a pair \(p_0\) and
compose its restricted character with \(1-\theta\) (`reduced`). This is a
homomorphism to the dual centre (`twisting`) because a central
representative and its twist are both central (`reduced_central`). For
every pair the image of this composite under the torus embedding is
`b`, so injectivity of the torus embedding `R.e` shows that every pair
has the same composite. The component comparison `local_value` turns
`unramified V` into `SplittingFiniteness.unramifiedOutside V`, so the
parameters of the pairs satisfying `unramified V` lie in
`SplittingFiniteness.bounded` for this common homomorphism. Under
ellipticity `EllipticFiniteness.finiteness` shows that this set is
finite, and injectivity of \(p\mapsto P_p\) gives finiteness of the set
of pairs itself.

## Separation

At a finite place of \(F\) with a single place of \(E\) above it and a
local Weil map, `PairFiniteness.finiteness` shows that two distinct pairs
with the same localized class have, outside any finite set of places of
\(F\), a local idèle class and an element of the splitting kernel over
it where the sharp values differ. By `local_value` for both pairs, these
sharp values are the components of \(\chi_p\) and \(\chi_r\), which
gives the asserted inequality.
