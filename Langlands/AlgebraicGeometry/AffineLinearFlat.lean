import Mathlib.AlgebraicGeometry.Morphisms.Flat
import Mathlib.RingTheory.MvPolynomial.Basic

/-! # Surjective affine-linear maps of affine spaces are flat

A surjective affine-linear map `K^ι ⟶ K^κ` of finite-dimensional affine spaces over a field
`K`, viewed as a morphism of schemes `Spec K[x_i] ⟶ Spec K[y_j]`, is flat. In the proof of
Proposition 5.7.2 of Ngô, *Le lemme fondamental pour les algèbres de Lie* (printed p. 103),
this is how the surjectivity of the linear evaluation of sections on truncated jets yields
codimension estimates by pullback.
-/

universe u

open AlgebraicGeometry

namespace Langlands.AlgebraicGeometry.AffineLinearFlat

/-- The `K`-algebra map `K[y_j : j ∈ κ] ⟶ K[x_i : i ∈ ι]` sending `y_j` to the affine-linear
form `c j + Σ_i A(e_i)_j x_i`, where `e_i = Pi.single i 1` is the standard basis of `K^ι`.
On `K`-points it is the map `v ↦ A v + c`. -/
noncomputable def comorphism (K : Type u) [Field K] {ι κ : Type u} [Fintype ι] [DecidableEq ι]
    (A : (ι → K) →ₗ[K] (κ → K)) (c : κ → K) : MvPolynomial κ K →ₐ[K] MvPolynomial ι K :=
  MvPolynomial.aeval fun j ↦
    MvPolynomial.C (c j) + ∑ i, MvPolynomial.C (A (Pi.single i 1) j) * MvPolynomial.X i

/-- For a field `K`, a finite type `ι`, a type `κ`, a surjective `K`-linear map
`A : K^ι ⟶ K^κ` and `c ∈ K^κ`, the morphism `Spec K[x_i : i ∈ ι] ⟶ Spec K[y_j : j ∈ κ]`
given by `comorphism K A c` is flat. -/
def FlatStatement : Prop :=
  ∀ (K : Type u) [Field K] (ι κ : Type u) [Fintype ι] [DecidableEq ι]
    (A : (ι → K) →ₗ[K] (κ → K)), Function.Surjective A → ∀ c : κ → K,
      Flat (Spec.map (CommRingCat.ofHom (comorphism K A c).toRingHom))

end Langlands.AlgebraicGeometry.AffineLinearFlat
