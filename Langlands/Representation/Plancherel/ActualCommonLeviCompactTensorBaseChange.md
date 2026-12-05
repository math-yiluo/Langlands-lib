# Fixed compact carriers under a change of inducing representative

The actual coefficient fibers of a common-Levi parabolic are identified with
one fixed compact tensor carrier by `ActualCommonLeviCompactTensor.compactTensorEquiv`:
restriction to `K` of both factors of the induced tensor, after the
functional-preserving identification of the smooth dual of the induced
twist. This module compares that identification for two inducing
representations related by an equivalence of twists. Waldspurger, *La formule
de Plancherel pour les groupes p-adiques (d'après Harish-Chandra)*, VI.4.1(ii),
printed pp. 312–313 (`waldspurger-2003-plancherel`), writes the quantities
attached to the twist `σ_λ` of a fixed representative `σ` in coordinates
attached to `σ`. Restricting to `K` makes the twist invisible.

## Statements

The setting is that of `ActualCommonLeviCompactTensor`: `χ` with literal Levi
`M(F)`, a cocharacter `ψ` with the same centralizer, and `K` in Iwasawa
position for `P(ψ)`. `A` and `B` are smooth representations of `M(F)`.

- `dualBaseChangeEquiv χ τ a`: for an identification `a` of the twist of `A`
  by `τ` with `B`, the identification of the twist of `Ǎ` by `τ⁻¹` with `B̌`
  given by inverse pullback along `a` (`dualTwistEquiv`, `smoothContragredientEquiv`).

- `compactTensorEquiv_coefficientCongr`: let `e` identify the twist of `A` by
  `z` with the twist of `B` by `w`, and let `a` identify the twist of `A` by
  `τ` with `B`, with the same underlying linear map: `e v = a v` for all `v`.
  Then for every vector `v` of the coefficient fiber of `A` at `z`,

  ```text
  compactTensorEquiv_B,w (coefficientCongr e v)
    = (E ⊗ E') (compactTensorEquiv_A,z v),
  ```

  where `E` is the compact base change along `a` (`compactBaseChange`) and
  `E'` the compact base change along `dualBaseChangeEquiv χ τ a`.

- `trivialTwistEquiv χ B w hw`: if the twisting character of `w` is trivial,
  the twist of `B` by `w` is `B` itself, by the identity of the carrier.

- `compactTensorEquiv_coefficientCongr_trivial`: the special case of
  `compactTensorEquiv_coefficientCongr` where `e` identifies the twist of `A`
  by `z` with the twist of `B` by a parameter `w` with trivial twisting
  character, and `a` is `e` followed by `trivialTwistEquiv`.

- `chartBaseChange χ K hK ψ hψ τ a`: for `a` identifying the twist of `A` by
  `τ` with `B`, the linear map `E ⊗ E'` of compact coefficient carriers, with
  `E` the compact base change along `a` and `E'` the compact base change along
  `dualBaseChangeEquiv χ τ a`. `chartBaseChange_tmul` computes it on pure
  tensors, and `compactTensorEquiv_coefficientCongr_chart` restates
  `compactTensorEquiv_coefficientCongr_trivial` with it.

- `unitaryChart_representativeTransport`: let `P` be a parabolic presentation,
  `z`, `w` unitary parameters, the twisting character of `w` trivial, and `e`
  an identification of the twist of `A₁` by `z` with the twist of `A₂` by `w`.
  For every vector `Y` of the coefficient fiber of `A₁` at `z`,

  ```text
  unitaryChart_A₂,w (representativeTransport e Y)
    = chartBaseChange (trivialTwistEquiv ∘ e) (unitaryChart_A₁,z Y).
  ```

  Here `trivialTwistEquiv ∘ e` is `e` followed by the removal of the trivial
  twist (`e.trans (trivialTwistEquiv …)` in Lean).

  This is `compactTensorEquiv_coefficientCongr_chart` for the cocharacter,
  centralizer equation and Iwasawa decomposition of `P`.

- `representativeTransport_trans`: representative transports compose: the
  transport along `e₂` of the transport along `e₁` is the transport along the
  composite `e₁.trans e₂`.

## Proof

For `representativeTransport_trans`, both sides are evaluated pointwise
(`ActualConjugateLeviTensor.coefficientCongr_eval`). The factorwise transport
`productCoefficientLeviEquiv` of the composite is the composite of the
factorwise transports, by induction on tensors (`TensorProduct.inductionOn`):
on pure tensors both sides are equal by definition, and both sides are
additive.

For `compactTensorEquiv_coefficientCongr`, both sides are linear in `v`, and the coefficient fiber is the image of the
tensor product of the induced representation and the induced smooth dual
(`tensorEquiv`). On a pure tensor `f ⊗ ℓ`,
`ActualConjugateLeviTensor.coefficientCongr_tmul` computes the transport
factorwise, and `compactTensorEquiv_tmul` computes the compact chart
factorwise. The two first factors agree pointwise on `K`, because the
compact base change acts on values by `a` (`compactInductionBaseChangeEquiv_eval`)
and the transport acts by `e`. The two second factors agree pointwise because
both are inverse pullbacks of the same functional, along `e` and along `a`,
whose inverses agree.
