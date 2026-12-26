# The hyperspecial stable Lie family at the full Levi subset

The module `Langlands.Endoscopy.Nonstandard.HyperspecialFamilyProof` proves
`HyperspecialFamilyStatement` of
[UnitRealizationSteps](UnitRealizationSteps.md) as the theorem
`Langlands.Endoscopy.Nonstandard.PrescribedDiagrams.Realization.hyperspecialFamily`,
with the bound
`N = 0`. This is the step of the characteristic-zero unit realization
(Waldspurger, *L'endoscopie tordue n'est pas si tordue*, §§1.7 and 4.10) in
which the stable Lie family of a quasi-split group with a hyperspecial model
is built from the group, the model and its Lie lattice, and its positive
stable value is identified with a positive sum of orbital integrals of the
lattice indicator.

## The positive value of the family

`Langlands.Endoscopy.Weighted.FullLevi.positiveValue_family` works with the local Levi datum
`localLevi A hG M₁ hM₁ charts Q E hQ` of
`Langlands.Endoscopy.Nonstandard.FullLeviLocal`, a point `g` and a torus
isomorphism `t` as given by `exists_localLevi`, and a local Lie family `U` of
this datum. For a regular parameter `b` with
`toralOrbit Set.univ (pointTransport φ X) = b.val`, a nonempty stable class
`stableToralClass A.pin X`, a Haar measure `dg` giving mass one to the
integral points of `M₁`, any `D : StableFamily dg X`, the lattice indicator
`f`, and any measures `mm` of `U.family.data b`, it shows

  `(U.family.data b).positiveValue mm = positiveSum D f`.

The class sum `U.family.data b` is by definition
`RationalLie.ofModel M₁ point closed volume Y` for the class points `point`
of `U.y b` and the vertex family `Y` of the parabolic charts
(`LocalOrbit.data`). The Arthur weights are one (`arthurWeight_eq_one`) and
the class points represent the rational orbits of the stable class exactly
once (`representatives_family`), so `positiveValue_ofModel` of
`Langlands.Endoscopy.Nonstandard.FullLeviClassSum` applies.

## The statement

Given the data of `HyperspecialFamilyStatement`, substitute `S = Set.univ`
and let `hG` be the connected reductivity that comes with quasi-splitness.

1. `exists_localLevi` gives charts, a pinning `Q` over the separable closure,
   coordinates `E` with compatibility `hQ`, integrality of
   `C := localLevi A hG M₁ hM₁ charts Q E hQ`, and `g`, `t` as above.
2. For every row `i` of the trivial induction,
   `LocalLieFamilyStatement.unit` gives an integral standard local Lie
   family `U i` of `C` in the frame `(fullDiagram h i).frame e`. Its three
   inputs are proved in the Library: `localLieFamily`, `rationalPinned` and
   `leviHeightStatement`.
3. The stable Lie family is `⟨fullDiagram h, fun _ => C, U⟩`
   (`Langlands.Endoscopy.Nonstandard.FullLeviDiagram`). It is unramified: each
   `U i` is integral and the ambient group and the Levi are both the
   quasi-split group `A.group`.
4. For a measure system `m`, a parameter `b`, a point `X` with
   `toralOrbit Set.univ (pointTransport φ X) = b.val`, a nonempty stable class
   and `D`, `positiveStable_eq_row` reduces the positive stable value to the
   positive value of the full row. Its parameter is the image of `b` under
   the identity restriction, which is `b` (`identityRestriction_map`). Then
   `positiveValue_family`, applied to the full row with the measures `m`,
   gives `positiveSum D f`.

The module also declares, as local instances, the Borel measurable structure
on the relative flat that the local Lie families use for their vertex
measure.
