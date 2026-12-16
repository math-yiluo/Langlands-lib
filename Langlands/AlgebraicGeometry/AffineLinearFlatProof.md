# Proof that surjective affine-linear maps of affine spaces are flat

Module: `Langlands.AlgebraicGeometry.AffineLinearFlatProof`.

This module proves `Langlands.AlgebraicGeometry.AffineLinearFlat.FlatStatement` as the theorem
`flat`: for a field `K`, a finite index type `ι`, an index type `κ`, a surjective `K`-linear map
`A : (ι → K) →ₗ (κ → K)` and `c : κ → K`, the morphism of schemes
`Spec K[x_i] ⟶ Spec K[y_j]` given by `comorphism K A c` (`y_j ↦ c_j + Σ_i A_{j i} x_i`) is flat.
The statement and its role in the proof of Proposition 5.7.2 of Ngô, *Le lemme fondamental pour
les algèbres de Lie*, are described in `AffineLinearFlat.md`.

## Route

The idea is that a surjective affine-linear map becomes, after an affine change of coordinates
on the source, a coordinate projection `K[y_κ] → K[z_σ, y_κ]`, which is flat because a
polynomial ring over a ring is free over it.

1. **Linear forms as polynomials.** `lin f = Σ_i f(e_i) x_i` is the linear polynomial of a linear
   functional `f` on `K^ι`; it is additive and compatible with scalars and finite sums, and
   `lin (proj i) = x_i`.
2. **Rows are independent.** The rows `ℓ_j = proj_j ∘ A` are linearly independent in the dual
   space, because `A` is surjective: applying a relation `Σ g_j ℓ_j = 0` to a preimage of
   `e_j` gives `g_j = 0`.
3. **Extending to a basis.** `Module.Basis.sumExtend` extends `(ℓ_j)` to a basis `b` of the dual
   indexed by `σ ⊕ κ` with `b (inr j) = ℓ_j`; the dual of `K^ι` is finite-dimensional, so
   `σ ⊕ κ` is finite.
4. **Change of coordinates.** For a basis `b` of the dual indexed by `τ` and constants `c'`,
   `toFun b c' : K[y_τ] → K[x_ι]`, `y_s ↦ c'_s + lin (b s)`, is a `K`-algebra isomorphism: its
   inverse is `invFun b c'`, `x_i ↦ Σ_s (dualVec b s)_i (y_s - c'_s)`, where `dualVec b s` are the
   vectors of `K^ι` dual to `b` (from `Module.Basis.dualBasis` and `Module.evalEquiv`). The two
   composites are checked on generators (`toFun_invFun`, `invFun_toFun`).
5. **Factorization.** With `c' = Sum.elim 0 c`, `comorphism K A c = toFun b c' ∘ rename inr`, where
   `rename inr : K[y_κ] → K[y_{σ ⊕ κ}]` is the inclusion of the `κ` variables.
6. **Flatness.** `rename inr` is flat (`flat_rename_inr`): composed with
   `MvPolynomial.sumAlgEquiv`, it is the algebra map `K[y_κ] → (K[y_κ])[z_σ]`, and a polynomial
   ring is flat over its coefficients. Bijective ring maps are flat, flatness is stable under
   composition, and `HasRingHomProperty.Spec_iff` transfers flatness of the ring map to the
   morphism of affine schemes.
