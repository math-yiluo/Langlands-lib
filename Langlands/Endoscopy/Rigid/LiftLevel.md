# `Langlands.Endoscopy.Rigid.LiftLevel`

Every class of `Ȳ_{+,tor}` admits a representative and a level at which Kaletha's map (4.2)
is defined (T. Kaletha, *Rigid inner forms of real and p-adic groups*, Ann. of Math. 184
(2016), §4.1, the discussion of Fact 4.1 and of the map (4.2)): for `y ∈ Ȳ_{+,tor}` there are
`ȳ ∈ Ȳ = X_*(S̄)` with class `y` and a level `(E/F, n)` such that `Gal(K/E)` acts trivially on
`Ȳ`, `N_{E/F}(ȳ) = 0` and `n ȳ ∈ q_*(Y)`. These are the hypotheses of the field `lifts` of
`IsKalethaTorusFamily` (`Langlands.Endoscopy.Rigid.TateNakayama`).

## Contents

- `torusAction_latticeMap`: `q_*` is Galois-equivariant
  (`cocharacterLattice.galoisRepresentation_postcompose`).
- `augmentationImage_le_range`: `I Y ⊆ q_*(Y)`, since `σ(q_* y) - q_* y = q_*(σ y - y)`.
- `torusAction_out_mul`, `norm_smul_eq`: for a level whose group `Gal(K/E)` acts trivially,
  the norm `N_{E/F} = ∑_{τ ∈ Γ_{E/F}} τ̃` (with `τ̃` the chosen representative of `τ`)
  satisfies `N_{E/F}(σ m) = N_{E/F}(m)`: replacing `τ̃ σ` by the representative of `τ σ` changes
  the action by an element of `Gal(K/E)`, and `τ ↦ τ σ` permutes `Γ_{E/F}`.
- `norm_eq_zero_of_mem`: `N_{E/F}` vanishes on `I Y` (span induction).
- `exists_lift_level`: the statement above, for `K` a separable closure of `F` and `S̄` a torus.

## Proof of `exists_lift_level`

Take any representative `ȳ` of `y` and `k > 0` with `k ȳ ∈ I Y` (`y` is torsion; the integer
annihilator is replaced by its absolute value). By
`LocalDuality.NormalizerCocycleLift.exists_finiteGalois_torusAction_eq` there is a finite
Galois subextension `E/F` with `Gal(K/E)` acting trivially on `Ȳ`; the level is
`(E/F, k)`, given by the open normal subgroup `Gal(K/E)` (`InfiniteGalois.normal_iff_isGalois`).
Then `k ȳ ∈ I Y ⊆ q_*(Y)` (`augmentationImage_le_range`), and `k N_{E/F}(ȳ) = N_{E/F}(k ȳ) = 0`
(`norm_eq_zero_of_mem`). Since `S̄_K` is split
(`AlgebraicFundamentalGroup.isSplitTorus_baseChange_of_isSepClosure`), `Ȳ` is torsion-free
(`IsSplitTorus.torsionFree_cocharacterLattice`), so `N_{E/F}(ȳ) = 0`.
