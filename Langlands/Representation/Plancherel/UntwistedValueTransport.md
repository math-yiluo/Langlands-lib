# Untwisted coefficient values along identity vector maps

Module `Langlands.Representation.Plancherel.UntwistedValueTransport`.

For a smooth representation `A` of a subgroup `M` and an unramified character
`u` of `M`, `productCompactTwistTensorEquiv ν u A` identifies the coefficient
tensors `A_u ⊗ (A_u)^∨` of the twist `A_u = A ⊗ u` with `A ⊗ A^∨`. It is the
identity on vectors and on functionals.

## Results

- `untwist_congr_untwist_symm_eq`: let `e₁ : A_{u₁} ≃ B_{w₁}` and
  `e₂ : A_{u₂} ≃ B_{w₂}` be inducing equivalences with the same vector map
  (`∀ v, e₁ v = e₂ v`). Then the maps of untwisted coefficient values
  `untwist ∘ coefficientTensorCongr eᵢ ∘ untwist⁻¹` agree. So such a family of
  transports acts on untwisted values by one map, whatever the characters.
- `untwist_conjugateValue_congr_of_eq`: let `S : X ≃ A_z` be an equivalence of
  representations of `M`, and `e` an equivalence from the conjugate
  `(conjugationFunctor g hM).obj X` of `X` to the twist `B_w` of a
  representation `B` of `N`. Suppose `e ∘ S⁻¹` acts on vectors as a fixed
  equivalence `ι` from the conjugate of `A` to `B`. Then the untwisted value of
  `e (conjugateValue (S⁻¹ t))` is `ι (conjugateValue (untwist t))`. The proof
  checks this on pure tensors, as in `untwist_conjugateValue_of_eq`.
- `untwist_conjugateValue_congr`: the same statement with `S` applied to the
  value instead of inverted: if `e v = ι (S v)` for every vector `v` of `X`,
  the untwisted value of `e (conjugateValue t)` is
  `ι (conjugateValue (untwist (S t)))` for every coefficient tensor `t` of `X`.
- Same-carrier equivalences. Each is the identity map of the carrier, and each
  hypothesis says that the two actions agree pointwise:
  - `pullbackTwistTwistEquiv`: `(f^*(A ⊗ α)) ⊗ β ≃ (f^*A) ⊗ γ` when
    `β m · α (f m) = γ m`;
  - `pullbackPullbackTwistTwistEquiv`: the same after a further pullback `f₁`,
    when `β m · α (f (f₁ m)) = γ m`;
  - `pullbackPullbackEquiv`: `f₂^* f^* A ≃ A` when `f (f₂ x) = x`;
  - `pullbackTwistPullbackEquiv`: `f₂^*((f^*A) ⊗ β) ≃ A` when `f (f₂ x) = x`
    and `β (f₂ x) = 1`;
  - `pullbackThreeEquiv`: `f₃^* f₁^* f^* A ≃ fP^* A` when
    `f (f₁ (f₃ x)) = fP x`;
  - `pullbackTwistThreeEquiv`: `f₃^*((f₁^* f^* A) ⊗ β) ≃ fP^* A` when also
    `β (f₃ x) = 1`.
- `productInducedCoefficientTransport_eq_of_target`: if the target `B` is
  irreducible and admissible, the product transport along an equivalence
  `A ≃ B` does not depend on the equivalence. The proof writes `b` as
  `a` followed by the automorphism `a⁻¹ b` of `B`, and applies the Library's
  Schur-lemma statement `productInducedCoefficientTransport_independent` to
  that automorphism.
- `smoothFunctions_ext`: two smooth induced functions with the same values at
  every point are equal.

These lemmas are stated for abstract subgroups of an abstract group. They are
used to show that, for the actual inducing representatives of a unitary orbit,
the composite of the intrinsic compact charts with the dynamic compact charts
does not depend on the torus parameter.
