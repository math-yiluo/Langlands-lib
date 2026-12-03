# Restriction of test sections to the lower Levi

Waldspurger defines the operator `c_{P'|P}(s, ω)` with target the outer induced tensor space
`Ind_{P_s}^G(sE) ⊗ Ind_{P̃_s}^G(sĚ)` in V.1, printed pp. 288–289
(`waldspurger-2003-plancherel`, SHA-256
`4b6a6162cd0b3863703fb2f65d1698f926caf813114917f2084c16e38f2e30f7`).
The component formulas for `v_s` and `v̌_s` in the proof of V.1.1, printed p. 289, restrict
the two induced sections to `M'` and multiply them by `δ_{P'}⁻¹ᐟ²` and `δ_{P̄'}⁻¹ᐟ²`,
respectively. These components enter the lower coefficient on p. 290.

The map `cFactorCompactRestriction` of `RationalWeakExpansionFactorCompact` gives the
corresponding restriction from the compact picture of `P(ψ_α)` at `K` to that of `P(χ_s)`
in `M'` at `K'`. This module proves that restriction carries right `Q`-invariance and a
prescribed value on `Q ∩ K` to the lower test subgroup `Q' = K' ∩ ι⁻¹(Q)`. It gives the
support bound `(P(χ_s) ∩ K') Q'` when the upper section vanishes on `K ∩ M'` off
`(P(ψ_α) ∩ M')(Q ∩ M')`. These properties are used in
`Langlands.Plancherel.compactPictureDualPairing_eq_of_test`.

## Generic statements

Let `e : L →* G` be a homomorphism of groups, `K ⊆ G` and `K' ⊆ L` open subgroups, and `Q` a
subgroup of `G`.

- `lowerTestSubgroup K' e Q`: the subgroup of `K'` of points `k` with `e(k) ∈ Q`;
  `mem_lowerTestSubgroup` unfolds membership.
- `isOpen_lowerTestSubgroup`: it is open in `K'` when `e` is continuous and `Q` is open.

Assume `e(K') ⊆ K` (`hKL`), and let `V : K → X` be any function. Write `V ∘ e` for the function
`k ↦ V(e(k))` on `K'`.

- `lowerTest_mul`: if `V(k q) = V(k)` for all `k ∈ K` and `q ∈ K ∩ Q`, then
  `(V ∘ e)(k q) = (V ∘ e)(k)` for all `k ∈ K'` and `q ∈ Q'`.
- `lowerTest_eval_of_mem`: if `V = x` on `K ∩ Q`, then `V ∘ e = x` on `Q'`.
- `lowerTest_eval_eq_zero`: let `P` and `M_b` be subgroups of `G` and `P_L` a subgroup of `L`
  with `e(L) ⊆ M_b`, `e(l) ∈ P` only for `l ∈ P_L`, and every point of `Q ∩ M_b` the image of
  a point of `K'`. If `V(k) = 0` for every `k ∈ K ∩ M_b` that is not a product `p q` with
  `p ∈ P ∩ M_b` and `q ∈ Q ∩ M_b`, then `V ∘ e` vanishes off `(P_L ∩ K') Q'`
  (`compactTestSupport P_L K' Q'`).

## Statements on the lower Levi

Here `G` is connected reductive over a nonarchimedean local field `F` with a maximal split torus
`i`, `ν` is a generic cocharacter, `I, I'` are sets of simple roots, `ζ` is a standard
cocharacter of `P_I`, `n` is a normalizer point with `n M_I n⁻¹ ⊆ M_{I'}`, and `α` is a
cocharacter with dynamic Levi `M(α) = M_{I'}`. As in `RationalWeakExpansionFactorCompact`,
`L = M_{I'}` is the lower ambient group (`lowerAmbient`), `χ_s` the conjugated cocharacter in
it (`lowerCocharacter`), `ψ_α = aux(α, β)` the auxiliary cocharacter for the conjugated
cocharacter `β` of `ζ` by `n`, and `ι : L(F) ≃ M(α)` the point equivalence of the realization
of the dynamic Levi `M(α)` by `L` (`RepresentedDynamicTransport.pointEquiv`).

- `lowerPointHom`: the homomorphism `ι_G : L(F) →* G(F)`, `l ↦ ι(l)`;
  `lowerPointHom_apply` unfolds it, `continuous_lowerPointHom` and `lowerPointHom_mem_levi`
  (`ι_G(l) ∈ M(α)`).
- `lowerPointHom_eq_of_centralizer`: for a second cocharacter `α'` with the same dynamic Levi
  `M(α') = M_{I'}`, the two maps agree: `ι_G(l) = ι'_G(l)` for every `l ∈ L(F)`. Both send `l`
  to its image `j(l)` in `G(F)` under the Levi inclusion `j = Standard.leviHom`.
- `mem_lowerParabolic_of_lowerPointHom_mem`: if `ι_G(l) ∈ P(ψ_α)` then `l ∈ P(χ_s)`;
  conversely `lowerPointHom_mem_of_mem_lowerParabolic`: if `l ∈ P(χ_s)` then
  `ι_G(l) ∈ P(ψ_α)`.

Let `K` be a compact open subgroup of `G(F)` with an Iwasawa decomposition for the minimal
parabolic, `K'` a compact open subgroup of `L(F)` with `L(F) = P(χ_s) K'`, `B` a smooth
representation of `M_I`, `z` a point of the unramified characters, and `Rc` the compact
restriction `cFactorCompactRestriction`. Assume `ι_G(K') ⊆ K` (`hKL`).

- `cFactorCompactRestriction_eval_of_mem`: `(Rc z v)(k) = v(ι_G(k))` for `k ∈ K'`.
- `cFactorCompactRestriction_mul_lowerTest`: if `v` is right invariant under `K ∩ Q`, then
  `Rc z v` is right invariant under `Q'`.
- `cFactorCompactRestriction_eval_lowerTest`: if `v = x` on `K ∩ Q`, then `Rc z v = x` on
  `Q'`.
- `cFactorCompactRestriction_eval_eq_zero`: let `P` be a subgroup of `G(F)` such that
  `ι_G(l) ∈ P` implies `l ∈ P(χ_s)`. If every point of `Q ∩ M(α)` is `ι_G(k)` for some
  `k ∈ K'`, and `v` vanishes at the points of `K ∩ M(α)` outside `(P ∩ M(α))(Q ∩ M(α))`, then
  `Rc z v` vanishes off `(P(χ_s) ∩ K') Q'`.
- `cFactorCompactRestriction_eval_eq_zero_of_auxiliary`: the case `P = P(ψ_α)`, with the
  hypothesis on `P` given by `mem_lowerParabolic_of_lowerPointHom_mem`.

## Proofs

The generic statements are unfoldings: `e(k q) = e(k) e(q)` with `e(q) ∈ K ∩ Q`;
`e(q) ∈ K ∩ Q` for `q ∈ Q'`; and for the support statement, if `e(k) = p q` with
`p ∈ P ∩ M_b`, `q ∈ Q ∩ M_b`, choose `l ∈ K'` with `e(l) = q`; then `l ∈ Q'`,
`e(k l⁻¹) = p ∈ P`, so `k l⁻¹ ∈ P_L`, and `k = (k l⁻¹) l` lies in `(P_L ∩ K') Q'`.

`lowerPointHom` composes `ι` with the inclusion of `M(α)` in `G(F)`; it is continuous because
`ι` is a homeomorphism. For `lowerPointHom_eq_of_centralizer`,
`RepresentedDynamicTransport.pointEquiv_apply_coe` computes both point equivalences as
`l ↦ j(l)`. The two parabolic memberships are the two directions of
`RealizedLeviTransport.parabolic_mem` applied to `auxiliary_realization`, which writes
`P(ψ_α)` as the extension of `P(χ_s)` from `M(α)` (`Dynamic.extendFromCentralizer`).

For `k ∈ K'`, `cFactorCompactRestriction_eval` gives
`(Rc z v)(k) = δ^{1/2}(ι(k))⁻¹ · v(ι_G(k))`, where `δ^{1/2}` is the half modulus of
`P(α) = M(α)U(α)` (`HaarModulus.closedHalfCharacter`). Since `ι(k) ∈ K` is in the compact
subgroup, `HaarModulus.closedHalfCharacter_eq_one_of_mem_compactOpen` gives
`δ^{1/2}(ι(k)) = 1`. The three remaining statements apply the generic ones to
`V(k) = v(k)` and `e = ι_G`, with `M_b = M(α)` and `P_L = P(χ_s)` for the support statement.
