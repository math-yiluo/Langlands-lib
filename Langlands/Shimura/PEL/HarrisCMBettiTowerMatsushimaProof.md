# Matsushima's formula for the complexified Betti tower of the Harris CM Shimura varieties

`cmHarrisBettiTowerMatsushima` proves `CMHarrisBettiTowerMatsushimaStatement D C ρ` (module
`HarrisCMBettiTowerMatsushimaStatement`) with exactly the hypotheses of that proposition:
`[IsCMField F]`, `[IsScalarTower E F A]`, `[IsScalarTower ℚ F A]` and `[Module.Finite K W]`,
together with the ambient datum `D : CentralSimpleUnitaryData E F A (r + 1)`, the signature
charts `C`, `[Module.Finite ℚ A]` and the algebraic representation `ρ` of
`D.rationalInvolution` base changed to `K` on `W`.

The theorem says: if `A` is a division algebra (`D.IsDivision`), then for every algebra
structure of `ℂ` over `K`, every finite type `I` and every degree `i`, the representation of
`GG(𝔸_f)` (`D.rationalInvolution.FiniteAdelicPoints`) on the complexified Betti tower
`colim_U ℂ ⊗_K (I → H^i(Sh_U(ℂ), W))` (the colimit `towerAction` of
`cmHarrisComplexBettiLevelCohomology D C ρ I i` over the small levels) is equivalent
(`Representation.Equiv`) to the direct sum, over the pairs `(j, χ)` with `j ∈ I` and `χ` a
character of the positive real scalars, of the action of `GG(𝔸_f)` on the relative Lie algebra
cohomology `H^i(𝔤_ℂ, K∞; 𝒜_χ ⊗ W_{χ⁻¹})`. Here `𝒜_χ` is the space of automorphic forms of
central character `χ` and `W_{χ⁻¹}` the space of coefficient vectors of central character
`χ⁻¹`.

## Proof

The proof is one term: the passage from levels to the tower
`cmHarrisBettiTowerMatsushimaStatement_of_level` (module
`HarrisCMBettiTowerMatsushimaReduction`), which proves
`CMHarrisBettiLevelMatsushimaStatement D C ρ → CMHarrisBettiTowerMatsushimaStatement D C ρ`,
applied to `cmHarrisBettiLevelMatsushima D C ρ` (module `HarrisCMBettiLevelMatsushimaProof`),
which proves the level-wise formula `CMHarrisBettiLevelMatsushimaStatement D C ρ`. Both
theorems take the same explicit arguments and instance hypotheses as the tower statement.

For orientation, the two inputs say the following.

- `cmHarrisBettiLevelMatsushima`: for division data, every embedding `K → ℂ` and every degree
  `i`, the presheaf `U ↦ ℂ ⊗_K H^i(Sh_U(ℂ), W)` on the small CM levels is isomorphic to
  `U ↦ ⨁_χ H^i(𝔤_ℂ, K∞; 𝒜_χ^{K_U} ⊗ W_{χ⁻¹})`, where `𝒜_χ^{K_U}` are the automorphic forms of
  central character `χ` fixed by the compact open level attached to `U`. It is proved in the
  Library from the de Rham comparison and the comparison of automorphic forms with smooth
  functions in relative cohomology.
- `cmHarrisBettiTowerMatsushimaStatement_of_level`: the automorphic forms of each central
  character form a smooth representation of `GG(𝔸_f)` and the levels are cofinal among the
  open subgroups. The relative cohomology of the fixed vectors therefore injects compatibly
  into that of all automorphic forms, and these images exhaust it. A family of injective,
  compatible maps whose images span the target identifies the colimit over the levels, and
  this passes to the direct sum over `j ∈ I`.

## Sources

Harris–Taylor, *The Geometry and Cohomology of Some Simple Shimura Varieties* (2001), §III.2,
printed p. 103, state Matsushima's formula for the limit over levels of the cohomology of the
Shimura varieties. Borel–Wallach, *Continuous Cohomology, Discrete Subgroups, and
Representations of Reductive Groups*, 2nd ed. (2000), Corollary VII.2.7 and Theorem VII.5.2
(printed pp. 142 and 148), prove it for a single cocompact discrete subgroup, that is, at one
level. The Lean proof adds no argument of its own: it combines the level-wise theorem with the
passage to the tower, as described above.
