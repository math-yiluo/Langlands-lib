# Covers of the punctured line split at an end

The module `Langlands.Correspondence.Laumon.SplitCovers` defines `IsSplitCoverAt κ e E` for a
finite étale cover `E` of `𝔾_m = gmOpen κ` over a field `κ` and an end `e`
(`Langlands.Correspondence.Laumon.TameCovers`).

## Definition

Let `Ω̄ = AlgebraicClosure (endGenericClosure κ)`, so that `gmEndPoint κ e : Spec Ω̄ → 𝔾_m` is the
geometric point of `𝔾_m` at the end `e`. A point `x` of the fibre of `E` at this geometric point is a
morphism `x.left : Spec Ω̄ → E` over `𝔾_m`, with ring map `Scheme.pointRingHom x.left : Γ(E) → Ω̄`
(weil-conjectures's ring map of a geometric point of a scheme).

`IsSplitCoverAt κ e E` holds when, for every such point `x` and every global section `b` of `E`,
the value `Scheme.pointRingHom x.left b` lies in the image of the end field
`endField κ → Ω̄`. In words: every geometric point of `E` over the end `e` is already defined
over the end field, so that the cover is split, without ramification and without residue field
extension, over the punctured end trait.

## Use

Over an algebraically closed field `κ`, a cover tame at an end becomes split at that end after
pulling back along a power map `x ↦ x ^ N` for a suitable positive exponent `N` prime to the
characteristic of `κ`: a common multiple of the ramification indices of the cover over that end
works (Abhyankar's lemma, together with the algebraically closed residue field of the end), and
for a cover tame at both ends a common multiple of the indices over both ends works at both.
Neither the base-field hypothesis nor the choice of exponent can be dropped. Over `𝔽₃` the
constant cover `𝔾_m` over `𝔽₉` of `𝔾_m` over `𝔽₃` is tame at both ends, every power pullback is
again this constant cover, and it is not split, because `2` has no square root in `𝔽₃((t))`.
Over an algebraically closed field of characteristic `3`, the tame cover `u ^ 2 = x` pulled back
along the fifth power map is `u ^ 2 = t ^ 5` at `0`, which is still ramified there although `5` is
invertible.

A cover split at both ends extends over `ℙ¹` without ramification at `0` and `∞`. That is the
classical route to the classification of the tame covers of `𝔾_m` over an algebraically closed
field by the Kummer covers, the statement `GeometricTameKummerCofinalityStatement` of
`Langlands.Correspondence.Laumon.TameCovers`. This module contains the definition only.
