# Factors paired by a scalar extension and an identification of centers

Let `F` be a field, `ι` a finite index type, `K i` fields which are `F`-algebras,
and `d i` natural numbers. `MatrixProduct K d` is the product `∏ᵢ M_{dᵢ}(Kᵢ)` of
matrix algebras. Let `A` be an `F`-algebra and

`c : Subalgebra.center F A ≃ₐ[F] Subalgebra.center F (MatrixProduct K d)`

an isomorphism of centers. The module splits `A` into factors indexed by `ι`, one
for each matrix factor, and studies them.

## Central idempotents and factors

- `matrixFactorScalar F i k` is the central element of `∏ᵢ M_{dᵢ}(Kᵢ)` with the
  scalar matrix `k` in the factor `i` and zero elsewhere. It is additive and
  multiplicative in `k`, it sends `algebraMap F (K i) r` to `r • matrixFactorScalar F i 1`,
  and `matrixFactorScalar F i 1 = Pi.single i 1`. These elements for `k = 1` form a
  complete family of orthogonal idempotents
  (`completeOrthogonalIdempotents_matrixFactorScalar`).
- `pairedIdempotent c i` is the element of `A` corresponding under `c` to
  `matrixFactorScalar F i 1`. These are complete orthogonal central idempotents of
  `A`.
- `PairedFactor c i` is the corner ring `eᵢ A eᵢ` at `eᵢ = pairedIdempotent c i`
  (Mathlib's `IsIdempotentElem.Corner`). Mathlib's decomposition along complete
  orthogonal central idempotents gives `pairedFactorRingEquiv : A ≃+* ∀ i, PairedFactor c i`.
  It sends `pairedIdempotent c i` to `Pi.single i 1`.
- `pairedFactorScalar c i : K i →+* PairedFactor c i` sends `k` to the component `i`
  of the central element of `A` corresponding to `matrixFactorScalar F i k`. Its image
  commutes with the factor, which makes `PairedFactor c i` a `K i`-algebra. The
  `F`-algebra structure is the one through `K i`, and the scalar tower
  `F → K i → PairedFactor c i` holds. With these structures `pairedFactorAlgEquiv`
  is an `F`-algebra isomorphism `A ≃ₐ[F] ∀ i, PairedFactor c i`.
- `isCentral_pairedFactor`: the center of `PairedFactor c i` is the image of `K i`
  under its scalar map. This holds also when `d i = 0`; then the idempotent and the
  factor are zero, and the image of `K i` is the zero ring.
  A central element `w` of the factor gives the central element `w'` of `A` with
  components `w` at `i` and zero elsewhere. Its image `c w'` is fixed by
  multiplication with `Pi.single i 1`, so it vanishes outside the factor `i`. Its
  component `i` is central in `M_{dᵢ}(Kᵢ)`, hence a scalar matrix `k` by Mathlib's
  `Matrix.center_eq_range`. So `c w' = matrixFactorScalar F i k` and
  `w = pairedFactorScalar c i k`.

## After a scalar extension

Now let `E/F` be a field extension and
`e : E ⊗[F] A ≃ₐ[E] E ⊗[F] MatrixProduct K d` an `E`-algebra isomorphism.

- `tensorMatrixRingEquiv F E K m` is the ring isomorphism
  `E ⊗[F] M_m(K) ≃ M_m(E ⊗[F] K)`, composed from Mathlib's `matrixEquivTensor` and
  the associativity of the tensor product.
- `idealsMeetCenter_tensor_matrixProduct`: `E ⊗[F] ∏ᵢ M_{dᵢ}(Kᵢ)` is isomorphic to
  `∏ᵢ M_{dᵢ}(E ⊗[F] Kᵢ)` (Mathlib's `Algebra.TensorProduct.piRight`). This is a
  product of matrix rings over commutative rings, so its nonzero ideals meet its
  center (`IdealsMeetCenter.matrix`, `IdealsMeetCenter.pi`).
- `idealsMeetCenter_pairedFactor`: through `e` the same holds for `E ⊗[F] A`. It
  descends to `A` (`IdealsMeetCenter.of_scalarExtension`), and so to each factor
  `PairedFactor c i` (`IdealsMeetCenter.pi_factor`). This needs no compatibility of
  `e` with `c`.

The remaining statements assume that `e` is compatible with `c` on centers:

`hc : ∀ z, 1 ⊗ₜ (c z : MatrixProduct K d) = e (1 ⊗ₜ (z : A))`,

and that each `K i` is finite-dimensional over `F`.

- `piFactorLinearEquiv Φ i hΦ`: an `E`-algebra isomorphism of products
  `Φ : (∀ i, R i) ≃ₐ[E] ∀ i, S i` with `Φ (Pi.single i 1) = Pi.single i 1` restricts
  to the `E`-linear isomorphism `R i ≃ S i`, `x ↦ Φ (Pi.single i x) i`. Since
  `Pi.single i 1 * y = Pi.single i (y i)`, the image of `Pi.single i x` is supported
  in the factor `i`, and the same holds for the inverse.
- `finrank_pairedFactor`: `Module.finrank (K i) (PairedFactor c i) = d i ^ 2`. The
  isomorphism `Φ` from `∀ i, E ⊗[F] PairedFactor c i` to
  `∀ i, E ⊗[F] M_{dᵢ}(Kᵢ)` is the composite of `Algebra.TensorProduct.piRight`, the
  scalar extension of `pairedFactorAlgEquiv`, and `e`. By `hc` it sends
  `Pi.single i 1` to `Pi.single i 1`. So `E ⊗[F] PairedFactor c i` and
  `E ⊗[F] M_{dᵢ}(Kᵢ)` have the same dimension over `E`, and the two factors have the
  same dimension over `F`. With the tower law this reads
  `[Kᵢ : F] · finrank_{Kᵢ} (PairedFactor c i) = dᵢ² · [Kᵢ : F]`, and `[Kᵢ : F] > 0`
  is cancelled.
- `isSimpleRing_pairedFactor`: if moreover `d i ≠ 0`, then `PairedFactor c i` is a
  simple ring. It is nontrivial because its dimension over `K i` is positive. Its
  nonzero central elements are images of nonzero elements of `K i`
  (`isCentral_pairedFactor`), hence units, and
  `IdealsMeetCenter.isSimpleRing` applies.

Under the hypotheses of `isSimpleRing_pairedFactor`, each factor `PairedFactor c i`
is therefore a simple `K i`-algebra, the scalar map identifies `K i` with its
center, and its dimension over
`K i` is `dᵢ²`.
