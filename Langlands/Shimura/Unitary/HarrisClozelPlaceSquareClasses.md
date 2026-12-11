# Finitely many square classes after completing a number field extension

The module `Langlands.Shimura.Unitary.HarrisClozelPlaceSquareClasses` (namespace
`Langlands.Shimura.HarrisClozel`) shows that for an extension of number fields `K / E` the
squares have finite index in the units of `K ⊗_E E_u` for every finite place `u` of `E`, and in
the units of `K ⊗_{E,τ} ℝ` for every real embedding `τ : E → ℝ`. Both algebras are finite
products of completions of `K`, and in the units of each completion of a number field the
squares have finite index.

This is the finiteness hypothesis
`[Finite ((K ⊗[E] R)ˣ ⧸ (powMonoidHom (α := (K ⊗[E] R)ˣ) 2).range)]` of the module
`HarrisClozelRegularFibreRepresentatives`, verified for `R = E_u` and for `R = ℝ` (through `τ`).

## Group-theoretic results

- `finite_quotient_pow_of_mulEquiv e n`: for an isomorphism `e : M ≃* N` of commutative groups,
  if the `n`-th powers have finite index in `N`, they have finite index in `M`.
- `finite_quotient_pow_pi n`: in a product `Π i, M i` of commutative groups over a finite index
  type, the `n`-th powers have finite index if they have finite index in every factor.
- `finite_quotient_pow_units_of_ringEquiv e n`: for a ring isomorphism `e : R ≃+* S` of
  commutative rings, if the `n`-th powers have finite index in `Sˣ`, they have finite index in
  `Rˣ`.
- `finite_quotient_pow_units_pi n`: the same for the units of a finite product of commutative
  rings `Π i, R i`, from finiteness in every `(R i)ˣ`.

## Completions of a number field

Here `K` is a number field.

- `finite_quotient_sq_adicCompletion w`: for a finite place `w` (a height one prime of `𝓞 K`),
  the squares have finite index in `(K_w)ˣ`, where `K_w = w.adicCompletion K`. The proof equips
  `K_w` with the local field structure of the Library's `Global.CompletionPadic.topologicalData w`
  and applies `GaloisCohomology.Local.finite_quotient_range_powMonoidHom`, which holds for `n`
  invertible in a nonarchimedean local field (here `2 ≠ 0` because `K_w` has characteristic
  zero).
- `finite_quotient_sq_completion w`: for an infinite place `w`, the squares have finite index in
  `(K_w)ˣ`, from the Library's `Global.Arithmetic.SUnitIdelePowerQuotient.infinite_power_finiteIndex`.

## Real embeddings

Here `E` is a field.

- `isReal_ofRealHom_comp τ`: for a ring homomorphism `τ : E → ℝ`, the complex embedding
  `E → ℝ → ℂ` is real.
- `isReal_mk_ofRealHom_comp τ`: the infinite place of this embedding is real.
- `realPlaceCompletionAlgEquiv τ`: the isomorphism of `E`-algebras between `ℝ`, an `E`-algebra
  through `τ`, and the completion of `E` at the infinite place of `τ`. It is the inverse of the
  Library's `InfinitePlace.Completion.ringEquivRealOfIsReal`; the proof checks that it is
  compatible with the two structure maps from `E`.

## Main results

Here `E` and `K` are number fields and `K` is an `E`-algebra.

- `finite_quotient_sq_tensor_adicCompletion u`: for a finite place `u` (a height one prime of
  `𝓞 E`), the squares have finite index in `(K ⊗_E E_u)ˣ`. The Library's
  `PlaceTensor.fieldTensorEquiv u` identifies `K ⊗_E E_u` with the product of the completions
  `K_w` over the finite places `w` of `K` above `u`, a finite product.
- `finite_quotient_sq_tensor_real τ`: for a ring homomorphism `τ : E → ℝ`, with `ℝ` an
  `E`-algebra through `τ`, the squares have finite index in `(K ⊗_E ℝ)ˣ`. The ring isomorphism
  used is `K ⊗_E ℝ ≅ K ⊗_E E_p ≅ E_p ⊗_E K ≅ Π_{q | p} K_q`, where `p` is the infinite place of
  `τ`, the first step is `realPlaceCompletionAlgEquiv τ`, and the last is the Library's
  `Global.AdelicFunctoriality.infiniteTensorEquiv p` onto the product of the completions of `K`
  at the infinite places above `p`.

## Origin

Clozel (1991, Section 4.3, printed p. 122 onwards) compares, place by place, finite sums of
twisted orbital integrals over the twisted classes of a regular norm fibre with sums of orbital
integrals over the classes of a stable class of the unitary group; at a place `v` these classes
inject into a quotient of the units of the completed centralizer by norms, which contains the
squares. Clozel uses the finiteness of these sums without stating it as a separate result. This
module derives the finiteness of the square classes at the places of `E` from the local
finiteness of square classes in a nonarchimedean local field of characteristic zero and at the
archimedean places, which the Library provides; the module's own content is the reduction to
these local facts through the place decompositions of `K ⊗_E E_u` and `K ⊗_E ℝ`.
