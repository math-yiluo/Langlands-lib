# Coefficient conjugation on integral Lie modules

## Setting

`R` is a domain with fraction field `K`, `G` is an affine group scheme
over `Spec K` (`IsAffineHom G.X.hom`) and `M : IntegralModel R K G`. `A`
is a domain with fraction field `L`, with algebra maps `R → A → L` and
`R → K → L` forming scalar towers, and `M.baseChange A L` is the model of
`baseChanged K L G` with coefficients extended along `R → A`. No ring is
assumed local. The module declares a local instance that
`baseChanged K L G` is affine over `Spec L`.

## Definition

`coefficientConjugateLie α X`, for an `R`-algebra automorphism
`α : A ≃ₐ[R] A` and an element `X` of the integral Lie module
`(M.baseChange A L).LieModule`. The Lie module is the additive group of
the kernel of reduction `M_A(A[ε]) → M_A(A)` on dual-number points.
`Lie.kernelBaseChangeLinearEquiv R A M.group A` identifies it with the
dual-number kernel of the original group scheme `M.group` with
coefficients in `A`. On that kernel `α` acts by `lieKernelMapLinear
M.group α`, which applies `α` to both coefficients of `A[ε]` and fixes
`R`. The definition conjugates this action by the identification.

## Result

`lieMap_coefficientConjugateLie`. Let `σ` be an automorphism of `L` over
`K` with `ι ∘ α = σ ∘ ι` for `ι = algebraMap A L`. Then for every `X`,

`(M.baseChange A L).lieMap (coefficientConjugateLie α X)`
`= (GenericLie.equiv A Gₗ).symm (Lie.baseChangeGaloisEquiv K L G σ
(GenericLie.equiv A Gₗ ((M.baseChange A L).lieMap X)))`,

where `Gₗ = baseChanged K L G`. Here `lieMap` is the actual generic Lie
map of the integral model, and `Lie.baseChangeGaloisEquiv K L G σ` is the
`σ`-semilinear Galois action on the Lie algebra of `Gₗ` coming from `G`.
The integral conjugation thus becomes the Galois conjugation on the
generic Lie algebra.

## Proof

The private `L`-linear equivalence `genericLieOriginalCoefficients` sends
the Lie kernel of `Gₗ` with coefficients in `L` to the Lie kernel of
`M.group` with coefficients in `L`. It composes the base-change
comparison `Lie.kernelBaseChangeLinearEquiv K L G L`, the inverse of the
comparison along the generic-fibre isomorphism `M.genericIso`, and
`Lie.kernelBaseChangeLinearEquiv R K M.group L`. Three private lemmas
compute through it.

- `genericLieOriginalCoefficients_coefficientSquare`. On a Lie kernel
  element of the generic fibre of `M.baseChange A L`, transported to `Gₗ`
  by the generic-fibre isomorphism `baseChangeGenericIso`, it agrees with
  the two successive base-change comparisons along `A → L` and `R → A`.
  The proof compares the underlying dual-number points after projection to
  `M.group`, using `baseChangeGenericIso_hom_fst`.
- `genericLieOriginalCoefficients_lieMap`. It sends the generic Lie image
  of `X` to the original-coefficient kernel element of `X` with its
  coefficients changed along `A → L`. It unfolds `lieMap` through
  `genericLieEquiv` and the previous lemma, then applies
  `Lie.kernelBaseChangeLinearEquiv_naturality`.
- `genericLieOriginalCoefficients_galois`. It turns
  `Lie.baseChangeGaloisEquiv K L G σ` into the coefficient change along
  `σ` on the Lie kernel of `M.group`. It uses
  `Lie.baseChangeGaloisEquiv_apply`, the commutation
  `lieKernelTargetLinear_map` of coefficient change with the target map
  of `M.genericIso.inv`, and naturality again.

After applying the injective maps `GenericLie.equiv A Gₗ` and
`genericLieOriginalCoefficients`, both sides of the theorem are
coefficient changes on the Lie kernel of `M.group` with coefficients in
`A`. The left side changes along `ι ∘ α`, the right side along `σ ∘ ι`,
each combined by `Lie.kernelCoefficientMap_comp`. These composites
are equal as `R`-algebra maps by the hypothesis.

## Source

Kaletha and Prasad, *Bruhat–Tits Theory: A New Approach* (2023),
`kaletha-prasad-2023-bruhat-tits-new-approach`, SHA-256
`05ad9a284a2577b34d1a270228b74dfb28f520561ae7772d8f38dddb78938732`.

- Proposition A.5.19(3), printed p. 642 (PDF p. 673). For integers
  `2n ≥ m ≥ n > 0` and a flat coefficient algebra it gives an injective
  group homomorphism (A.5.1) into `(Lie(G) ⊗ M^n)/(Lie(G) ⊗ M^m)`. The
  homomorphism is surjective when the coefficient ring is local Henselian,
  and it is functorial in the group and in the coefficient ring.
  Functoriality in the coefficient ring includes the change of
  coefficients on the Lie side.
- The proof of Proposition B.10.16, printed p. 694 (PDF p. 725), invokes
  this coefficient-ring functoriality. It reduces the weakly induced torus
  comparison to a tamely ramified extension over which the torus becomes
  induced.
- Theorem 13.5.1(1), printed p. 474 (PDF p. 505), states that the
  Moy–Prasad isomorphism is compatible with unramified algebraic
  extensions.

The theorem here is a specialization of the Lie side of coefficient
functoriality to one automorphism `α` of the coefficient ring with field
companion `σ`; it is not a statement of the source. It makes the
compatibility explicit: the integral action is compatible with the Galois
action on `Lie(G) ⊗_K L`. It follows from naturality of the dual-number
kernels under base change.
