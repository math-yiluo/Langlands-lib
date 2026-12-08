# The comparison of stalks at the origin is an isomorphism

Module `Langlands.Correspondence.Laumon.LocalFourierOriginStalkIso`. It imports
`LocalFourierOriginStalkMap`.

## Result

`isIso_localFourierOriginStalkMap`: assume `InfiniteFourierLisseVanishingStatement` (`hL`),
`ψ ≠ 1`, and that every input `K` has a chart exchange `t` with
`IsLocalFourierChartExchange ℓ ψ .zeroInfinity K t` (`hX`). Let
`Lb^* P ⟶ K|_{T₀}[-1] ⟶ j₀! V ⟶ Lb^* P[1]` be a distinguished triangle with second arrow `q`,
where `b : T₀ ⟶ Spec k` is the structure map of the trait at the origin. Let `t` be a chart
exchange for `K` and `θ` a shift comparison of the vanishing cycles of the strict local kernel of
`V` (`IsChartVanishingShift`). Then the comparison of stalks
`localFourierOriginStalkMap ℓ ψ T bc K V q t θ` is an isomorphism, for every local Fourier system
`T` and kernel identification `bc`.

Mathematically, the pulled-back cone `Lb^* P` contributes nothing at the closed pair `(0, ∞')`.
The transformed kernel of the constant complex on the fibre of `K` at the origin has no vanishing
cycles there, by the vanishing over the lisse locus applied to that constant complex. This is the
argument of Fu (2014), Lemma 4.1, in the setting of Laumon's Lemme (2.4.2.1) (Laumon 1987).

## Proof

`localFourierOriginStalkMap` is a composite in which only the chart comparison
`localFourierChartComparison` needs an argument, since the other factors are isomorphisms
(`isIso_map_map_map_app_comp`). The proof first makes the nearby-cycle functor of the local chart
and the pullback to its special fibre triangulated. The chart comparison is then a composite of
three maps (`isIso_map_comp₃`). The outer two are isomorphisms by the exchange property `ht` and
the shift property `hθ`. The middle map is the map on third vertices of a morphism of cone
triangles, given by the local Fourier system `T` (`isIso_map_hom₃_of_exists`). Its first two
components are isomorphisms after pullback to the closed point, by
`isIso_map_map_localFourierStrictKernelIso_of_pulledBack`. The vanishing hypotheses there are:

- for the first component, the vanishing of the special fibre of the chart kernel of the constant
  complex `originConstantComplex ℓ K` (`isZero_infiniteFourierChartKernel_special`), transported
  along the isomorphism `t''.hom₁` of a chart exchange `t''` for that constant complex;
- for the second component, the two outer vertices of the vanishing-cycle triangle
  `chartVanishingTriangle` vanish (`isZero_map_obj₂`). These are the same special-fibre vanishing
  and the vanishing of the vanishing cycles of the constant complex at the strict point
  (`isZero_localFourierGlobalStrictPoint_vanishingCycles_upperStar`, which uses `hL` and `ψ ≠ 1`),
  transported along `t''.hom₃`.
