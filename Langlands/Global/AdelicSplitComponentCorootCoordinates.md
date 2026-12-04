# Coroot and central coordinates on `𝔞_Q`

Module `Langlands.Global.AdelicSplitComponentCorootCoordinates`, namespace
`Langlands.Global.ArthurTruncation`.

## Purpose

Let `Q` be the standard parabolic subgroup with `Δ_0^Q = SQ ⊆ Δ_0`. Arthur (*A trace formula for
reductive groups II*, 1980, p.115) and Lapid (*On Arthur's asymptotic inner product formula of
truncated Eisenstein series*, 2011, §2, p.311, and §7, p.324) use the decomposition
`𝔞_Q = 𝔞_Q^G ⊕ 𝔞_G`, the basis of `𝔞_Q^G` formed by the coroots `α^∨`, `α ∈ Δ_Q`, and the volume
`vol(𝔞_Q^G / L_Q)` of the lattice `L_Q` they span. In the Library `𝔞_Q` appears in three forms: as
the subspace `rootAnnihilator T SQ` of `𝔞_0 = V T`, as `Hom(X^*(Q), ℝ)` (the target of
`toCharacterDual`), and as `ℝ^n` through a basis `e` of `X^*(Q) ⊗ ℝ` (`parameterCoordinates`);
the volume is `corootCovolume`, the volume of a parallelepiped in `ℝ^n`. This module relates the
three forms. The statements are derived from the Library theorem
`ArthurParabolicSpaces.parabolicSpacesComparison` (Arthur 2005, §5, pp.24–26) and from the
coroot coordinates of the module `Langlands.Global.AdelicRelativeTruncationGammaTermConeFit`.

Notation: `Δ_0` is the finite set `simpleFinset`, `ϖ_α` (`α ∈ Δ_0`) are the weights
`ArthurRelative.weight` for `Δ_0`, `H_Q`, `H_G` are the projections of `H ∈ 𝔞_0` to `𝔞_Q`, `𝔞_G`
(`ArthurRelative.levelProjection` for `SQ` and for `Δ_0`), and `c_1, …, c_m` are vectors of
`𝔞_0`.

## The projection `𝔞_0 → Hom(X^*(Q), ℝ)`

* `toCharacterDual_levelProjection`: for `J ⊆ Δ_0`, the image of `H` in `Hom(X^*(P_J), ℝ)` is the
  image of its projection to `𝔞_{P_J}`: `H − H_{P_J}` lies in the span of the coroots of `J`
  (`ArthurRelative.sub_levelProjection_mem_span`), which is the kernel of `toCharacterDual`.
* `eq_zero_of_toCharacterDual_eq_zero`: `toCharacterDual` is injective on `𝔞_{P_J}`.

## The coordinates

The coordinate map below, the isomorphism and the statements about it take `e` to be a basis of
`X^*(P_J) ⊗ ℝ` for a set `J` of characters together with a proof of `J = SQ`. They therefore
apply both to `J = SQ` and to the index set of `Q` in the canonical standard parabolic family,
which is `SQ ∩ Δ_0`.

* `corootCentreVector SQ c : ℝ^{Δ_0 ∖ SQ} × ℝ^m → 𝔞_0` is the linear map
  `(t, y) ↦ ∑_α t_α (α^∨)_Q + ∑_r y_r c_r` (`corootCentreVector_apply`; the first sum is
  `ArthurRelative.splitCoordinateVector`).
* `corootCentreVector_weightCoordinates`: if `∑_r y_r c_r = H_G`, then the vector with coordinates
  `((ϖ_α(H))_α, y)` is `H_Q`. Indeed `H_Q − H_G = ∑_α ϖ_α(H) (α^∨)_Q`
  (`ArthurRelative.splitCoordinateVector_weightCoordinates`, module
  `Langlands.Global.AdelicTwistedPairingConeCoordinates`).
* `corootCentreVector_mem_rootAnnihilator`: the vectors lie in `𝔞_Q` when the `c_r` lie in `𝔞_G`.
* `corootCentreVector_injective`: the map is injective when the `c_r` are linearly independent
  vectors of `𝔞_G`: the weights `ϖ_α` recover `t` (`ArthurRelative.weight_splitCoordinateVector`)
  and vanish on `𝔞_G`.
* `corootCentreCoordinateMap SQ J e c : ℝ^{Δ_0 ∖ SQ} × ℝ^m → ℝ^n` is the composite of
  `corootCentreVector` with `toCharacterDual` and the coordinates of `e`
  (`corootCentreCoordinateMap_apply`).
* `corootCentreCoordinateMap_bijective`: it is bijective when `c` is a basis of `𝔞_G` (linearly
  independent, with span `rootAnnihilator T Δ_0`). Injectivity: the two injectivity statements
  above and the injectivity of the coordinates. Surjectivity: a point of `ℝ^n` is the image of
  some `H ∈ 𝔞_0` (`toCharacterDual` is surjective by `parabolicSpacesComparison`, the coordinates
  by `InducedInnerProductGram.coordinateMap_surjective`), `H_G` is a combination of the `c_r`, and
  `corootCentreVector_weightCoordinates` and `toCharacterDual_levelProjection` apply.
* `corootCentreEquiv hSQ J hJ e hc hspan : ℝ^{Δ_0 ∖ SQ} × ℝ^m ≃ ℝ^n`: the resulting linear
  isomorphism.
* `corootCentreEquiv_symm_apply`: if `∑_r y_r c_r = H_G`, the point of `ℝ^n` attached to
  `H ∈ 𝔞_0` (the coordinates of its image in `Hom(X^*(Q), ℝ)`) has the coordinates
  `((ϖ_α(H))_α, y)` under the isomorphism.
* `corootCentreEquiv_single`: the isomorphism sends the coordinate vector of `α ∈ Δ_0 ∖ SQ` to
  the coordinates of the image of the coroot `α^∨` (`corootVector D α`), and the coordinate vector
  of `r` to the coordinates of the image of `c_r`. These are the vectors that span the
  parallelepiped in the definition of `corootCovolume`.
