# Unramified twists and the local Fourier functor on the completed end

Fix a finite field `k`, a prime `ℓ` and write `X = LaurentSeries k` and
`K = endField k` for the henselian end field, whose completion is `X`. The
module `LocalFourierCompletedFunctor` builds, from an equivalence

`e : LocalFourierEndLisse k ℓ .zero ≌ LocalFourierSlopeLisse k ℓ`

preserving and reflecting irreducible monodromy, the functor
`localFourierCompletedSimpleFunctor e hIrr` on the simple lisse sheaves of
`Spec X`, and proves four of the five properties collected in
`HasLocalFourierClassLaws` (module `LadicFourierLisseFunctor`). This module
proves the fifth, compatibility with unramified twists, assembles the five,
and derives Laumon's rank-shift bijection `LaumonLadicTwistBijectionStatement`
(module `HenniartLadicStatement`) from four statements about the local
Fourier transform `F^(0,∞')`.

## Declarations

- `restrictTwistEquiv`: restricting the twist of a representation by a
  character `c` along `f` is the twist of the restriction by any character
  `c'` with `c ∘ f = c'`; the identity map is the equivalence.
- `IsLocalFourierStalkIdentification.twistEquiv`: let `W` and `W'` be
  identified with two local Fourier stalks `M` and `M'`
  (`IsLocalFourierStalkIdentification`), and let `τ : M ≅ M'` satisfy
  `τ (σ · x) = c(σ') · σ · τ x` for `σ = f σ'`
  (`IsTwistedIntertwining`). Then `θ'⁻¹ ∘ τ ∘ θ` is an equivalence from the
  restriction of `W` along `f` to the twist by `c` of the restriction of
  `W'`.
- `completionRestrictionMulEquiv`: `completionRestriction k` as an
  isomorphism of groups `Gal(ΩX/X) ≃* Gal(ΩK/K)`; it is bijective by
  `henselianCompletionGalois`.
- `endUnramifiedLine k ℓ χ`: the unramified line `unramifiedLine k ℓ χ` on
  `Spec k` pulled back to the punctured origin `Spec K`. Its pullback to `X`
  is `completedUnramifiedLine k ℓ χ .zero` by definition.
- `endUnramifiedCharacter k ℓ χ`: the character `χ` of `Gal(ΩX/X)`
  transported to `Gal(ΩK/K)` through `completionRestrictionMulEquiv`;
  `endUnramifiedCharacter_completionRestriction` says it takes the value
  `χ(σ')` at `completionRestriction k σ'`.
- `endUnramifiedLine_rank`, `endUnramifiedLine_monodromy`: the henselian
  line has rank one (`rank_endCompletionLisseFunctor_obj` and
  `completedUnramifiedLine_rank_monodromy`) and its monodromy is scalar
  multiplication by `endUnramifiedCharacter k ℓ χ`: by surjectivity of
  `completionRestriction k`, this is the second clause of
  `unramifiedLineMonodromy`.
- `endUnramifiedLineTensorRestrictEquiv`: after restriction along
  `completionRestriction k`, the monodromy of `V ⊗ endUnramifiedLine k ℓ χ`
  is equivalent to the twist by `χ` of the monodromy of `V`. This is
  `fieldMonodromyTensorLineEquiv` on `K`, restricted, followed by
  `restrictTwistEquiv`.
- `nonempty_iso_completedPreimage_tensor`: for a simple `G` on `X` and
  `L = completedUnramifiedLine k ℓ χ .zero`, the henselian preimage of
  `G ⊗ L` under `endCompletionSimpleEquivalence` is isomorphic to the
  henselian preimage of `G` tensored with `endUnramifiedLine k ℓ χ`. By
  `nonempty_iso_endCompletionLisseFunctor_obj_iff` it suffices to compare the
  pullbacks to `X`, and by full faithfulness of field monodromy on `X` it
  suffices to compare their monodromy. Both are equivalent to the twist by `χ`
  of the monodromy of `G`: the first by `completedSimpleMonodromyEquiv` and
  `completedUnramifiedLineTensorEquiv`, the second by
  `endCompletionMonodromyEquiv` and `endUnramifiedLineTensorRestrictEquiv`.
- `localFourierCompletedSimpleFunctor_tensor` (twist law): assume that `e`
  lifts `F^(0,∞')` for some `ψ` and compatible system `S`
  (`IsLocalFourierLisseLift`) and that `LocalFourierUnramifiedTwistStatement`
  (module `LocalFourierUnramifiedTwist`) holds. Then for every simple `G`
  on `X`, writing `F` for the functor, `F(G ⊗ L) ≅ F(G) ⊗ L`. Write `H` for
  the henselian preimage of `G` and `L_K` for `endUnramifiedLine k ℓ χ`.
  The monodromy of `F(G ⊗ L)` is the restriction of that of `e(H ⊗ L_K)`
  (`localFourierCompletedMonodromyEquiv` and
  `nonempty_iso_completedPreimage_tensor`). The lift identifies the monodromy
  of `e(H ⊗ L_K)` and of `e(H)` with the stalks `F^(0,∞')(H ⊗ L_K)` and
  `F^(0,∞')(H)`. The twist statement relates these stalks by an
  isomorphism that multiplies the action of `completionRestriction k σ'` by
  `χ(σ')`, so `IsLocalFourierStalkIdentification.twistEquiv` gives the twist
  by `χ` of the restricted monodromy of `e(H)`, that is, of the monodromy of
  `F(G)`. `completedUnramifiedLineTensorEquiv` identifies this twist with the
  monodromy of `F(G) ⊗ L`, and full faithfulness of field monodromy on `X`
  gives the isomorphism.
  Only the instance `φ = .zeroInfinity` of
  `LocalFourierUnramifiedTwistStatement` is used, for the `ψ` and `S` of the
  lift; in `laumonLadicTwistBijection_of_localFourier` the character `ψ` is
  nontrivial, which is the case stated by Henniart (§4.3).
- `hasLocalFourierClassLaws_localFourierCompletedSimpleFunctor`: for a prime
  `ℓ` different from the characteristic of `k`, a nontrivial `ψ`, a system
  `S` and an equivalence `e` lifting `F^(0,∞')`, the functor satisfies
  `HasLocalFourierClassLaws` given `LocalFourierZeroInfinityRankSwanStatement`
  and `LocalFourierUnramifiedTwistStatement`. The line of the twist clause
  is `completedUnramifiedLine k ℓ χ .zero`, with rank one and scalar
  monodromy `χ` by `completedUnramifiedLine_rank_monodromy`.
- `exists_addChar_padicAlgCl_ne_one`: a finite field `k` of characteristic
  `p` has a nontrivial additive character with values in `ℚ̄_ℓ`, the
  character `a ↦ ζ^{Tr(a)}` for a primitive `p`-th root of unity `ζ`
  (which exists since `ℚ̄_ℓ` is algebraically closed of characteristic zero)
  and the trace `Tr : k → ℤ/p`, which is nonzero
  (`FiniteField.trace_to_zmod_nondegenerate`). This is the construction of
  Mathlib's `FiniteField.primitiveChar`, with values in `ℚ̄_ℓ` itself.
- `laumonLadicTwistBijection_of_localFourier`: `LocalFourierEquivalenceStatement`,
  `LocalFourierZeroInfinityRankSwanStatement`, `LocalFourierConcentrationStatement`
  and `LocalFourierUnramifiedTwistStatement` imply
  `LaumonLadicTwistBijectionStatement`. For a finite field `k` and a prime
  `ℓ` with `ℓ ≠ 0` in `k`, choose a nontrivial `ψ`; the concentration
  statement supplies a compatible system `S`, and the equivalence statement
  for `ψ` and `S` supplies `e`, its lift of `F^(0,∞')` and its irreducibility
  clause. The functor `localFourierCompletedSimpleFunctor e hIrr` then
  satisfies `HasLocalFourierClassLaws`, and
  `laumonLadicTwistBijection_of_simpleLisseFunctor` with `transportedLadicSwan`
  gives the bijection. This theorem takes the four statements as hypotheses
  and does not prove them.

## Sources

- G. Laumon, *Transformation de Fourier, constantes d'équations
  fonctionnelles et conjecture de Weil*, Publ. Math. IHÉS 65 (1987),
  Théorème (2.4.3)(i) b)–c), printed p. 163, under the conventions (0.1),
  printed p. 134, that `ℓ` differs from the characteristic of `k`, and (0.2),
  printed p. 134, that the additive character `ψ` is nontrivial.
- G. Henniart, *La conjecture de Langlands locale numérique pour GL(n)*,
  Ann. Sci. ENS (4) 21 (1988), §4.3, printed p. 510: `F^(0,∞')` is an
  equivalence onto the representations with slopes `< 1`, with
  `s(F(σ)) = s(σ)` and `n(F(σ)) = n(σ) + s(σ)`, compatible with twisting by
  unramified `ℓ`-adic characters; hence a bijection of classes of
  irreducible representations at fixed Swan exponent shifting the dimension
  by `s`, compatible with unramified twists.

The transport of the twist compatibility from the henselian end to its
completion, and the assembly of the five laws, are the derived content of this
module.
