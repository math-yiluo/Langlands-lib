# A finite Galois extension containing two Galois extensions of an intermediate field

## Statement

`Langlands.FieldTheory.exists_finiteGalois_containing_over`: let `k ⊆ ℓ` be fields and let `K₁`,
`K₂` be finite Galois extensions of `k` that contain `ℓ` (algebras over `ℓ` with
`IsScalarTower k ℓ K_i`). Then there is a field `K₃` with algebra structures over `k`, `ℓ`, `K₁`
and `K₂` forming the scalar towers `k ℓ K₃`, `k K₁ K₃`, `ℓ K₁ K₃`, `k K₂ K₃` and `ℓ K₂ K₃`,
such that `K₃/k` is finite and Galois.

The module `FiniteGaloisCompositeTower` proves the analogous statement for two finite separable
extensions of `k` without a common intermediate field; here the embeddings are compatible with
`ℓ`.

## Proof

Let `Ω` be an algebraic closure of `K₁`, with its `k`- and `ℓ`-algebra structures through `K₁`.
Since `K₂/ℓ` is finite, there is an `ℓ`-algebra embedding `φ₂ : K₂ → Ω` (`IsAlgClosed.lift`).
The images `E₁` of `K₁` and `E₂` of `K₂` are finite separable intermediate fields of `Ω/k`, and
so is their compositum `E = E₁ ⊔ E₂`. Take `K₃` to be the normal closure of `E` in `Ω`; it is
finite and Galois over `k` (`normalClosure.is_finiteDimensional`,
`IsGalois.normalClosure_of_isSeparable`) and contains `E₁` and `E₂`. The algebra structures of
`K₁` and `K₂` on `K₃` are the embeddings into `E_i ⊆ K₃`, and that of `ℓ` is the composite
`ℓ → K₁ → K₃`. The towers through `k` hold because the embeddings are `k`-algebra maps; the tower
`ℓ K₁ K₃` holds by definition; the tower `ℓ K₂ K₃` holds because `φ₂` is an `ℓ`-algebra map and
`ℓ → Ω` factors through `K₁`.
