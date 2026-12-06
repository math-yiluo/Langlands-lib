# `(𝔤, K)`-isomorphisms from block isomorphisms

Module `Langlands.Representation.NormalizedIntertwining.Archimedean.LeviGKEquiv`,
namespace `Langlands.NormalizedIntertwining.Archimedean.LeviTensor`.

Let `F = ℝ` or `ℂ` (any `RCLike F`), `G = GL_N(F)`, `K = unitaryCompact F N`, `B` a block
shape of `N` with blocks `GL_{n_i}(F)`, `K_i = unitaryCompact F n_i`, `δ` a family of block
representations and `s` a family of complex parameters. Modules `LeviTransfer`,
`LeviPrincipalSeries` and `LeviRestriction` construct transfers `Ψ = D.transfer κ` in both
directions between functions on `G` and the block induction `I(δ, s)`. This file assembles
them: blockwise `(𝔤, K)`-isomorphisms `E_i : U_i ≃ (δ_i)_K` from spaces `U_i` of functions on
`GL_{n_i}(F)` give a `(𝔤, K)`-isomorphism between the `K`-finite functions of a space `V` of
functions on `G` and `I(δ, s)_K`. This is the comparison "inducing in stages from isomorphic
blocks gives isomorphic induced modules" that Moeglin–Waldspurger 1989, Chapter I, use
implicitly when they identify a standard module with an induced representation. The file
also shows that the property "every `(𝔤, K)`-map vanishes on every proper `(𝔤, K)`-submodule"
transfers along `(𝔤, K)`-isomorphisms. It is internal infrastructure.

Here a `(𝔤, K)`-map is a member of `HarishChandraPair.coefficientIntertwiners`: a linear map
commuting with the `K`-actions and the actions of `𝔤_ℂ`.

## Statements

Linear extensions:

- `extendLinear U f`: for a subspace `U` of the functions `X → ℂ` and a linear map
  `f : U → (X → ℂ)`, a linear map on all functions extending `f` (chosen with
  `LinearMap.exists_extend`). `extendLinear_apply` and `extendLinear_apply_of_mem`: it agrees
  with `f` on `U`.

Transport along `(𝔤, K)`-isomorphisms (for any group `K`, Lie algebra `L` over `ℂ` and
`(L, K)`-modules `A₁, A₂, B₁, B₂`):

- `symm_mem_coefficientIntertwiners`: the inverse of a linear isomorphism that is a
  `(𝔤, K)`-map is a `(𝔤, K)`-map.
- `le_ker_of_linearEquiv e₁ e₂ he₁ he₂ hA`: let `e₁ : A₁ ≃ B₁` and `e₂ : A₂ ≃ B₂` be linear
  isomorphisms that are `(𝔤, K)`-maps, and suppose (`hA`) that every `(𝔤, K)`-map `A₁ → A₂`
  vanishes on every proper `(𝔤, K)`-submodule of `A₁`. Then every `(𝔤, K)`-map `T : B₁ → B₂`
  vanishes on every proper `(𝔤, K)`-submodule `W` of `B₁`: `W ≤ ker T`.

`(𝔤, K)`-maps of `K`-finite functions, for spaces `V₁, V₂` of functions on `G` whose
functions are smooth and which are stable under right translation by `K` and under right
derivatives:

- `restrict_mem_coefficientIntertwiners`: a linear map `Φ` of functions on `G` that maps the
  `K`-finite functions of `V₁` into those of `V₂` (`hΦ`) and commutes on them with right
  translation by `K` (`htr`) and with right derivatives `R_X` for all matrices `X` (`hder`)
  restricts to a `(𝔤, K)`-map `Φ.restrict hΦ` between the `(𝔤, K)`-modules of `K`-finite
  functions (`kFiniteRep`, `kFiniteLie`).
- `restrictEquiv Φ Φ' hΦ hΦ' h₁ h₂`: two linear maps of functions that map the `K`-finite
  functions of `V₁` and of `V₂` into each other and are mutually inverse there give a linear
  isomorphism of these spaces; `restrictEquiv_toLinearMap`: its underlying linear map is
  `Φ.restrict hΦ`.

The block equivalence:

- `blockForward δ E i` and `blockBackward δ E i`: for linear isomorphisms
  `E_i : U_i ≃ (δ_i)_K`, linear extensions of `E_i` and of `E_i⁻¹` to all functions on
  `GL_{n_i}(F)`; `blockForward_apply` and `blockBackward_apply` evaluate them on `U_i` and on
  `(δ_i)_K`.
- `exists_inducedEquiv κ δ s hχ hχb V hV hVK hVX hVPS U hUPS hUtr hUder hU E hEtr hEder hback`
  (`κ` a smooth Iwasawa factor of `G`): suppose
  - characters `χ` of the positions of `G` and `χb_i` of the positions of block `i` satisfy
    `χ_{(i, a)}(x) = χb_{i, a}(x) · |x|_F^{s_i}` (`hχ`, with `|x|_F = ‖x‖^{[F:ℝ]}`) and
    `χb_{i, a}(1) = 1` (`hχb`);
  - `V` is a space of smooth functions on `G` (`hV`), stable under right translation by `K`
    (`hVK`) and right derivatives (`hVX`), contained in the principal series `PS(χ)`
    (`hVPS`);
  - `U_i ≤ PS(χb_i)` (`hUPS`) is stable under right translation by `K_i` (`hUtr`) and right
    derivatives (`hUder`), and contains the block restrictions of the `K`-finite functions of
    `V` (`hU`);
  - `E_i : U_i ≃ (δ_i)_K` are linear isomorphisms commuting with right translation by `K_i`
    (`hEtr`) and with right derivatives (`hEder`);
  - every transfer with block spaces `U_i` takes its source into `V` (`hback`: for every
    `D : TransferData F B s U` and `h ∈ D.S`, `D.transfer κ h ∈ V`).

  Then there is a linear isomorphism `e` from the `K`-finite functions of `V` onto
  `I(δ, s)_K` (`inducedKFinite δ s`) that is a `(𝔤, K)`-map from
  (`kFiniteRep V hVK`, `kFiniteLie V hV hVK hVX`) to (`inducedRep δ s`, `inducedLie δ s`).

## Proof notes

- `le_ker_of_linearEquiv`: for `T : B₁ → B₂` and `W`, the composite `e₂⁻¹ ∘ T ∘ e₁` is a
  `(𝔤, K)`-map `A₁ → A₂` (by `symm_mem_coefficientIntertwiners` for `e₂`), and the preimage
  `e₁⁻¹(W)` is a `(𝔤, K)`-submodule of `A₁`, proper because `e₁` is surjective. By `hA`,
  `e₂⁻¹(T(w)) = 0` for `w ∈ W`, hence `T(w) = 0`.
- `restrict_mem_coefficientIntertwiners`: the `K`-condition is `htr` (`kFiniteRep_apply_coe`);
  the action of `𝔤_ℂ = ℂ ⊗ 𝔤` is checked on pure tensors `z ⊗ X`, where it is `z` times the
  right derivative (`kFiniteLie_tmul`, `kFiniteDerivative_apply_coe`), by `hder`, and extended
  by additivity (`TensorProduct.inductionOn`).
- `exists_inducedEquiv`: first the inverses `E_i⁻¹` also commute with right translation by
  `K_i` and right derivatives, since `(δ_i)_K` is stable under both
  (`rightTranslation_mem_kFiniteFunctions`, `rightDerivative_mem_kFiniteVectors`). Then
  - the forward transfer data `D₁ = restrictionTransferData …` (module `LeviRestriction`) has
    source the `K`-finite functions of `V`, block spaces `U_i` and maps `blockForward δ E i`
    into `(δ_i)_K`; its transfer maps into `I(δ, s)_K` (`transfer_mem_inducedKFinite`);
  - the backward transfer data `D₂ = inducedTransferData …` (module `LeviPrincipalSeries`)
    has source `I(δ, s)_K`, block spaces `(δ_i)_K` and maps `blockBackward δ E i` into
    `U_i`; its transfer maps into `V` by `hback`, hence into the `K`-finite functions of `V`
    (`transfer_mem_kFiniteFunctions`);
  - the two transfers are mutually inverse on these spaces by `transfer_transfer`, since
    `blockBackward δ E i` inverts `blockForward δ E i` on `U_i` and conversely on `(δ_i)_K`.

  `restrictEquiv` gives `e`, and `restrict_mem_coefficientIntertwiners` with
  `transfer_rightTranslation` and `transfer_rightDerivative` (module `LeviTransfer`) shows
  that `e` is a `(𝔤, K)`-map; `I(δ, s)` is smooth and stable under right translation and
  right derivatives (`rightTranslation_mem_inducedSpace`, `rightDerivative_mem_inducedSpace`).
