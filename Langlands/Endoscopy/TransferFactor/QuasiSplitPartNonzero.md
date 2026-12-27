# The product `Δ_I Δ_II Δ_III₂ Δ_IV` does not vanish at a strongly regular point

Module `Langlands.Endoscopy.TransferFactor.QuasiSplitPartNonzero`. Here `F` is a nonarchimedean
local field, `K` a separable closure of `F`, and `c : QuasiSplitChoice F K L G H` are choices
for the relative transfer factor of a quasi-split group `G` with `Weil.IsQuasiSplitTransferData`.
The module proves that the product
`deltaQuasiSplitPart` of the terms `Δ_I`, `Δ_II`, `Δ_III₂` and `Δ_IV` is nonzero when `c` is
admissible (`IsQuasiSplitChoice`) for a pair `(γ_H, γ_G)` with `γ_G` strongly regular. Write
`T = c.torus`, `T_H = c.torusH`, `δ_H = c.point ∈ T_H(F)` and `γ = f(δ_H) ∈ T(F)` for the
admissible embedding `f = c.embedding`.

## Source

R. P. Langlands and D. Shelstad, *On the definition of transfer factors*, Math. Ann. 278 (1987),
§3.3 (the term `Δ_II`, a product of values `χ_α((α(γ) - 1)/a_α)`) and §3.6 (the term
`Δ_IV = D_G(γ) D_H(γ_H)⁻¹`, a quotient of Weyl discriminants). These terms are defined for
strongly regular `γ_G`, where no root takes the value `1` at `γ`. T. Kaletha, *Rigid inner forms
of real and p-adic groups*, Ann. of Math. 184 (2016), proof of Proposition 5.6, pp. 601–606,
compares quotients of such products, which needs them to be nonzero.

## Contents

The first two results are statements about a Galois lattice `X` with representation `ρ` and a
rational point `t : Multiplicative X →* Kˣ` (`IsRationalPoint`), in the setting of
`Langlands.Endoscopy.TransferFactor.Toral`.

* `deltaII_ne_zero`: if no character `α ∈ R` has `α(t) = 1`, then
  `deltaII ρ R RH a χ t ≠ 0` for all `a`-data `a` and `χ`-data `χ`. The factor of an orbit `O`
  of `R \ RH` is evaluated at the representative `O.out`. This is a Galois conjugate `σβ` of an
  element `β ∈ R` (`exists_galois_eq_out`), and `(σβ)(t) = σ(β(t)) ≠ 1` by rationality. So the
  argument `(α(t) - 1)/a_α` is nonzero and `chiValue` returns the value of a character.
* `weylDiscriminant_ne_zero`: if `K/F` is Galois, `R` is a Galois root set
  (`IsGaloisRootSet`) and no `α ∈ R` has `α(t) = 1`, then `weylDiscriminant v R t ≠ 0` for
  every absolute value `v` of `F`. The product `∏_{α ∈ R} (α(t) - 1)` is Galois invariant,
  because `σ` permutes `R` and `σ(α(t)) = (σα)(t)`. It is therefore the image of an element
  `x ∈ F` (`InfiniteGalois.mem_range_algebraMap_iff_fixed`), and `x ≠ 0` because no factor
  vanishes. So `descend` returns `x`, and `√(v x) > 0`.

The remaining results concern group schemes over `F`.

* `characterValue_basePoints_symm_extend`: for `p ∈ T(F)` and a character `χ` of `T_K`, the
  value of `χ` at the `K`-point `(basePoints F K T).symm (GaloisPoint.extend F K T p)` of `T_K`
  is `pointValues F K T p χ`. Both points are the base change of `p`, once through
  `basePoints` and once through `rationalBaseChangePoint`.
* `isMaximalTorus_inclusionH`: for admissible choices `c`, the torus `T_H` is a maximal torus
  of `H`. This combines `Weil.transported_coroots` with `conjugatingIsoMaximalTorus`.
* `rootValue_ne_one_of_centralizerLeTorus`: if `c` is admissible and the centralizer of
  `γ = c.image` in `G(K)` lies in `T(K)` (`CentralizerLeTorus`), then no root `α` of `T` in `G`
  (`rootFinset K c.inclusion`) has `α(γ) = 1`. The root pairing `c.rootDatum` is the root datum
  of `(G_K, T_K)` (`IsRootDatumOf`), so its reflections come from points normalizing `T_K`, and
  the roots of `T_K` are its roots. `characterValue_root_ne_one` then excludes the value `1`.
* `rootValue_ne_one_of_centralizerLeImage`: if `c` is admissible and the centralizer of `γ_H`
  in `H(K)` lies in `T_H(K)` (`CentralizerLeImage`), then no root `β` of `T_H` in `H` has
  `β(δ_H) = 1`. The proof is the same, using the root datum of `(H_K, T_{H,K})` from
  `rootDatumExistence`.
* `deltaQuasiSplitPart_ne_zero` assumes `Weil.IsQuasiSplitTransferData`, with `γ_G` strongly regular
  (`IsStronglyRegularPoint`) and `c` admissible for `(γ_H, γ_G)`,
  and proves `deltaQuasiSplitPart D q a₀ dsc pair s₀ sH v c ≠ 0`.
  `Weil.choiceCentralizerLeTorus` and `Weil.endoscopicCentralizerLeTorus` provide the two
  centralizer conditions. `Δ_I` and `Δ_III₂` are units. `Δ_II` is nonzero by `deltaII_ne_zero`. `Δ_IV` is a
  quotient of two Weyl discriminants, nonzero by `weylDiscriminant_ne_zero`. The roots of `T`
  and of `T_H` form Galois root sets by `rootFinset_isGaloisRootSet`, and
  `pointValues` is rational by `isRationalPoint_pointValues`.
