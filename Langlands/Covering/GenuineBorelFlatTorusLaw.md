# Flat families and the induced law of the Borel intertwining integrals

Module `Langlands.Covering.GenuineBorelFlatTorusLaw`, namespace
`Langlands.Covering.GenuineAutomorphic`.

A flat family `F` through `f₀` (`IsFlatBorelFamily p f₀ F` of `GenuineEisensteinContinuation.lean`)
is `F ν g = ∏ᵢ ‖tᵢ‖^{νᵢ} f₀(g)`, where `t` is the diagonal of an Iwasawa factorization of `p(g)`
and `‖·‖` is the idele norm `IdeleAbsoluteValue.full K`. This module shows that the members of a
flat family satisfy the induced law `IsBorelInducedLaw` for the twisted characters `χ |·|^ν`, and
that the Borel intertwining integral `I_w` takes the family at `ν` to a function with the induced
law for `χ' |·|^{wν}`, where `χ'` is the conjugate of `χ` by the lifted permutation matrix and
`(wν)ᵢ = ν_{w⁻¹ i}`. Dividing `I_w (F ν)` by the height character of `wν` therefore gives a
function with the induced law for `χ'`. All statements are algebraic: where the intertwining
integrand is not integrable, the Bochner integral is `0` and the statements still hold.

## Setting

- `p : E →* GL_r(𝔸_K)` and `M` is a subgroup of `E` with `M ≤ borelPreimage p` and
  `M ≤ borelTorusPreimage p` (every `m ∈ M` lies over a diagonal matrix with idele entries).
- `U : UnipotentLiftFamily p s` for a lift `s : GL_r(K) →* E` of the rational points.
- For the intertwining results, as in `isBorelInducedLaw_borelIntertwiningIntegral` of
  `GenuineBorelIntertwiningTorusLaw.lean`: the kernel of `p` is central and killed by a positive
  integer `n`; `l` is a homomorphic lift of the adelic upper unitriangular group compatible with
  the block lifts of `U` (`IsCompatibleBorelLift U l`); `μ` is a σ-finite additive Haar measure on
  `𝔸_K` with the Borel σ-algebra; `χ'` is the conjugate of `χ` by `s(P_w)`
  (`IsConjugateCharacter (s (permGL K w)) χ χ'`).

## Definitions

- `borelHeightCharacterHom ν`: the character `t ↦ ∏ᵢ ‖tᵢ‖^{νᵢ}` of `(𝔸_K^×)^r` with values in
  `ℂˣ`; its value is `borelHeightCharacter ν t`.
- `borelTorusCoordinates hT`: for `hT : M ≤ borelTorusPreimage p`, the homomorphism
  `M →* (𝔸_K^×)^r` taking `m` to the ideles `t` with `p(m) = diag(t)`.
- `borelTorusTwist hT ν`: the character `m ↦ ∏ᵢ ‖tᵢ‖^{νᵢ}` of `M`, `p(m) = diag(t)`. For a
  character `χ` of `M`, `χ * borelTorusTwist hT ν` is the character written `χ |·|^ν` here.

## Results

On the height character `borelHeightCharacter ν t = ∏ᵢ ‖tᵢ‖^{νᵢ}`:

- `borelHeightCharacter_ne_zero`; `borelHeightCharacter_one` (value `1` at `t = 1`);
  `borelHeightCharacter_mul` (multiplicative in `t`); `borelHeightCharacter_add`
  (`ν + μ` gives the product); `borelHeightCharacter_zero`; `borelHeightCharacter_neg`
  (`-ν` gives the inverse).
- `borelHeightCharacter_comp_perm`: `borelHeightCharacter ν (t ∘ w)` equals
  `borelHeightCharacter (fun i => ν (w⁻¹ i)) t`.
- `norm_borelHeightCharacter`: its absolute value is `∏ᵢ ‖tᵢ‖^{Re νᵢ}`.

On Iwasawa diagonals (`IsBorelIwasawaDiagonal x t`: `x = βκ` with `β` upper triangular with
diagonal `t` and `κ` in the standard maximal compact subgroup):

- `IsBorelIwasawaDiagonal.upperTriangular_mul`: if `b` is upper triangular with diagonal entries `dᵢ`, then
  `b x` has the Iwasawa diagonal `d t`.
- `IsBorelIwasawaDiagonal.diagonal_mul`: `diag(d) x` has the Iwasawa diagonal `d t`.
- `IsBorelIwasawaDiagonal.unipotent_mul`: `u x` has the Iwasawa diagonal `t` for `u` upper
  unitriangular.

On the twist:

- `diagonalMatrixUnits_injective`: `t ↦ diag(t)` is injective.
- `map_eq_diagonalMatrixUnits_borelTorusCoordinates`, `borelTorusCoordinates_eq`: `p(m)` is
  `diag` of `borelTorusCoordinates hT m`, and these are the only such ideles.
- `borelTorusTwist_apply`: `borelTorusTwist hT ν m = borelHeightCharacter ν t` when
  `p(m) = diag(t)`; `norm_borelTorusTwist`: its absolute value is `∏ᵢ ‖tᵢ‖^{Re νᵢ}`.
- `borelTorusTwist_add`, `borelTorusTwist_zero`: `ν ↦ borelTorusTwist hT ν` turns sums into
  products and `0` into the trivial character.
- `IsConjugateCharacter.mul`: conjugate characters multiply: if `χ'` and `ψ'` are the conjugates
  of `χ` and `ψ` by `x`, then `χ' ψ'` is the conjugate of `χ ψ`.
- `isConjugateCharacter_borelTorusTwist`: if `x` normalizes `M` and `p(x) = P_w`, the conjugate of
  `borelTorusTwist hT ν` by `x` is `borelTorusTwist hT (fun i => ν (w⁻¹ i))`.
- `UnipotentLiftFamily.map_permGL`: `p(s(P_w)) = P_w` for the permutation matrix
  `P_w = GroupScheme.GeneralLinear.permGL`.

The induced law:

- `isBorelInducedLaw_of_isFlatBorelFamily`: if `IsBorelInducedLaw p U M hM χ f` and `F` is the
  flat family through `f`, then `IsBorelInducedLaw p U M hM (χ * borelTorusTwist hT ν) (F ν)`.
- `eq_borelHeightCharacter_mul_flatBorelFamily_neg`: for any `G : E → ℂ`,
  `G g = borelHeightCharacter ν t * flatBorelFamily p G (-ν) g` when `t` is an Iwasawa diagonal of
  `p(g)`. So `flatBorelFamily p G (-ν)` is `g ↦ G g / ∏ᵢ ‖tᵢ‖^{νᵢ}`.
- `isBorelInducedLaw_flatBorelFamily_neg`: if `G` satisfies the induced law for
  `χ * borelTorusTwist hT ν`, then `flatBorelFamily p G (-ν)` satisfies it for `χ`.
- `isBorelInducedLaw_borelIntertwiningIntegral_flat`: under the hypotheses of the setting, if
  `IsBorelInducedLaw p U M hM χ f` and `F` is the flat family through `f`, then
  `borelIntertwiningIntegral U μ w (F ν)` satisfies the induced law for
  `χ' * borelTorusTwist hT (fun i => ν (w⁻¹ i))`.
- `isBorelInducedLaw_flatBorelFamily_borelIntertwiningIntegral`: under the same hypotheses,
  `flatBorelFamily p (borelIntertwiningIntegral U μ w (F ν)) (-fun i => ν (w⁻¹ i))`, the
  intertwining integral divided by the height character of `wν`, satisfies the induced law for
  `χ'`.

## Proofs

**Height character.** Each factor `‖tᵢ‖^{νᵢ}` is a complex power of a positive real number, so the
identities are `Complex.mul_cpow_ofReal_nonneg`, `Complex.cpow_add`, `Complex.cpow_neg` and
`Complex.norm_cpow_eq_rpow_re_of_pos` factor by factor; nonvanishing follows from
`borelHeightCharacter_eq_exp_sum`. The permutation identity reindexes the product by `w`.

**Iwasawa diagonals.** If `x = βκ`, then `b x = (b β) κ` with `b β` upper triangular, and the
diagonal entries of a product of upper triangular matrices are the products of the diagonal
entries (`PrimitiveAdelicHeight.diag_mul_of_isUpperTriangular`).

**Twist.** `borelTorusCoordinates` chooses the ideles `t` with `p(m) = diag(t)`; by injectivity of
`diag` the choice is unique, which gives multiplicativity. For the conjugate,
`p(x⁻¹ m x) = P_w⁻¹ diag(t) P_w = diag(t ∘ w)` (`permGL_inv_mul_diagonalMatrixUnits_mul`), and
`borelHeightCharacter_comp_perm` rewrites the value.

**Induced law of a flat family.** Let `t` be an Iwasawa diagonal of `p(e)` and `p(m) = diag(d)`.
Then `p(m e)` has the Iwasawa diagonal `d t`, so
`F ν (m e) = ∏ ‖dᵢ tᵢ‖^{νᵢ} χ(m) δ_B^{1/2}(m) f(e) = χ(m) ∏ ‖dᵢ‖^{νᵢ} δ_B^{1/2}(m) F ν (e)`.
The lift `U.lift h x` lies over an upper unitriangular matrix (`IsUnipotentLift`,
`blockUnipotent_mem_upperUnipotent`), so `p(U.lift h x · e)` has the Iwasawa diagonal `t` and the
unipotent invariance of `f` passes to `F ν`.

**Intertwining.** `isBorelInducedLaw_borelIntertwiningIntegral` applies to `F ν` and the character
`χ * borelTorusTwist hT ν`, whose conjugate by `s(P_w)` is
`χ' * borelTorusTwist hT (fun i => ν (w⁻¹ i))` by `IsConjugateCharacter.mul`,
`isConjugateCharacter_borelTorusTwist` and `UnipotentLiftFamily.map_permGL`. Dividing by the
height character is the flat family at `-wν`, and `borelTorusTwist_add` cancels the twists.

## Relation to the source

Kazhdan and Patterson, *Metaplectic forms*, Publ. Math. IHÉS 59 (1984), §II.1, consider the
Eisenstein series `E(g, ω|·|^ν, f_ν)` of the flat sections `f_ν` through `f ∈ 𝓕₀(ω)` and the
intertwining operators `I_w`, which by Proposition II.1.2 (printed p. 110) map `𝓕₀(ω)` to `𝓕₀(ʷω)`.
This module proves the transformation-law part of that claim for the flat sections: `I_w f_ν` has
the law of `ʷω |·|^{wν}`, and `I_w f_ν` divided by the height character of `wν` has the law of
`ʷω`. It proves nothing about continuity, archimedean smoothness or finite level, which the space
`borelInducedFunctions` also requires.

[DOI 10.1007/BF02698770](https://doi.org/10.1007/BF02698770)
