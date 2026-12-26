# Kaletha §4.2, Step 3, from Corollary 3.7(2)

Source: T. Kaletha, *Rigid inner forms of real and p-adic groups*, Ann. of Math. 184 (2016)
(source id `kaletha-rigid-inner-forms-2016`), §4.2, Step 3.

`reductiveIsomorphismUniquenessReduction` proves `ReductiveIsomorphismUniquenessReductionStatement`
(`Langlands.Endoscopy.Rigid.FundamentalTorusStatement`): `FundamentalTorusRigidSurjectiveStatement`
(Corollary 3.7(2) in existence form) implies `ReductiveIsomorphismUniquenessStatement`.

## `exists_image`

Let `[Z_S → S]` be a valid `TorusObject`, `[Z → G]` a valid `ReductiveObject` and `f̄ : S̄ → Ḡ`.
For `y ∈ Ȳ_{+,tor}(Z_S → S)` there are `ȳ ∈ X_*(S̄)` representing `y` and `y' ∈ Ȳ_{+,tor}(Z → G)`
whose value is the class of the image of `ȳ` in `π₁(Ḡ)` (through
`LocalDuality.torusToFundamental` and `fundamentalGroupMap` of `f̄`, the form used in
`IsKalethaReductiveFamily.extends_torus`). The proof:

1. `PairingKernel.exists_trivial_level` gives a level `i₁` whose group acts trivially on `π₁(Ḡ)`;
   `KottwitzFields.exists_level` gives an open normal subgroup `N` acting trivially on `X_*(S̄)`.
   Their combination `i = i₁.sup ⟨N, 1⟩` has group `i₁ ∩ N`.
2. The first part of `ybarPlusTorNorm` (Fact 4.1) at the level `i` gives a representative `ȳ` of
   `y` with `∑_{τ ∈ Γ/(i₁ ∩ N)} τ ȳ = 0`.
3. `LocalDuality.torusFundamentalMap` (the map `X_*(S̄) → π₁(Ḡ)` above) is an intertwining map, so
   the image `m` of `ȳ` satisfies `∑_τ τ m = 0`; with the triviality of `i₁ ∩ N` on `π₁(Ḡ)` this
   is `IsNormZero`, so the class of `m` lies in the generating set of `YbarPlusTorRed`.

## The theorem

Let `ι, ι'` be two families with the properties of `IsKalethaReductiveFamily` for the torus family
`ι_T`, and `y ∈ Ȳ_{+,tor}(Z → G)`. `FundamentalTorusRigidSurjectiveStatement` gives a valid
`[Z_S → S]` with `f, f̄, g` compatible with `z` and `q` such that `schemeMap W T.z X.z f g hz` is
surjective. The class `ι(y) ∈ H¹_ab(u → W, Z → G)` is the image of some `c ∈ H¹(u → W, Z → G)`
(`AbelianizedH1.mk` is a quotient map), and `c` is the image of some `x ∈ H¹(u → W, Z_S → S)`.
Apply `exists_image` to `y_S = ι_T⁻¹(x)` to get `ȳ` and `y'`. The extension property
`extends_torus` of `ι` and of `ι'`, with `ι_T(y_S) = x`, gives
`ι(y') = [schemeMap x] = ι'(y')`. Since `[schemeMap x] = ι(y)` and `ι` is a bijection, `y = y'`,
so `ι(y) = ι'(y)`.
