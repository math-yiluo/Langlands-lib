import Langlands.Endoscopy.LocalDuality.InnerFormH1FiniteStatement

/-! # The torus normalizer of an inner form on `K`-points -/

noncomputable section

namespace Langlands.Endoscopy.LocalDuality

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme
open scoped _root_.CategoryTheory.MonObj

universe u

/-- The subgroups of `G(K)` used in the proof of Borel–Serre (Serre, *Galois cohomology*,
III.4.3, proof of Theorem 4; Platonov–Rapinchuk, proof of Theorem 6.14), for the Galois action
`σ ⋆ g = c(σ) σ(g) c(σ)⁻¹` on the `K`-points of the inner form of `G` defined by `c`. Let `F` be a
field of characteristic `0` with separable closure `K`, `G` an affine algebraic group over `F`,
`z : Z → G` central and `c : Gal(K/F) → G(K)` locally constant with `c(στ)⁻¹ c(σ) σ(c(τ))` in the
image of `Z(K)`. Then there are subgroups `N ⊇ C ⊇ T` and `U ≤ C` of `G(K)` such that:

* `N`, `C` and `T` are stable under `⋆`;
* `N` normalizes `C` and `T`, and `T` commutes with every element of `C`;
* `C = T · U`, `T ∩ U = 1`, and `C` has finite index in `N`;
* `U` is nilpotent and `u ↦ uⁿ` is a bijection of `U` for every `n ≠ 0`;
* `T` is divisible and has finitely many elements of each finite order `n`;
* (Hilbert 90) there is an open subgroup `Δ₀` of `Gal(K/F)` such that for every open subgroup
  `Δ ≤ Δ₀`, every locally constant `T`-valued `a` satisfying the cocycle identity for `⋆` on `Δ`
  is a coboundary on `Δ`;
* (Springer) every locally constant `1`-cocycle `b` for `⋆` is cohomologous to an `N`-valued
  cocycle: `g b(σ) (σ ⋆ g)⁻¹ ∈ N` for some `g` and all `σ`.

In the source, `T = T(K)` for a maximal `F`-torus `T` of the identity component of the inner form,
`N` is its normalizer, `C` its centralizer in the identity component (a Cartan subgroup, the
product of `T` and of its unipotent part `U`), and Hilbert 90 holds over a splitting field of
`T`. -/
def InnerFormTorusNormalizerStatement : Prop :=
  ∀ (F K : Type u) [Field F] [Field K] [Algebra F K] [IsSepClosure F K] [CharZero F]
    (G Z : GroupScheme (Spec (CommRingCat.of F))) [IsAffineHom G.X.hom]
    [LocallyOfFiniteType G.X.hom] (z : Z ⟶ G), IsCentral z →
    ∀ c : (K ≃ₐ[F] K) → G.affinePoints (CommAlgCat.of F K), IsLocallyConstant c →
      (∀ σ τ : K ≃ₐ[F] K, ∃ x : Z.affinePoints (CommAlgCat.of F K),
        Z.affinePointsTarget z (CommAlgCat.of F K) x = (c (σ * τ))⁻¹ * (c σ * σ • c τ)) →
      ∃ N C T U : Subgroup (G.affinePoints (CommAlgCat.of F K)),
        (∀ σ : K ≃ₐ[F] K, ∀ x ∈ N, c σ * σ • x * (c σ)⁻¹ ∈ N) ∧
        (∀ σ : K ≃ₐ[F] K, ∀ x ∈ C, c σ * σ • x * (c σ)⁻¹ ∈ C) ∧
        (∀ σ : K ≃ₐ[F] K, ∀ x ∈ T, c σ * σ • x * (c σ)⁻¹ ∈ T) ∧
        C ≤ N ∧ T ≤ C ∧ U ≤ C ∧
        (∀ n ∈ N, ∀ x ∈ C, n * x * n⁻¹ ∈ C) ∧ (∀ n ∈ N, ∀ t ∈ T, n * t * n⁻¹ ∈ T) ∧
        (∀ x ∈ C, ∀ t ∈ T, x * t = t * x) ∧ (∀ x ∈ C, ∃ t ∈ T, ∃ v ∈ U, x = t * v) ∧
        (∀ x ∈ T, x ∈ U → x = 1) ∧ Finite (N ⧸ C.subgroupOf N) ∧
        Group.IsNilpotent U ∧
        (∀ n : ℕ, n ≠ 0 → Function.Bijective fun v : U => v ^ n) ∧
        (∀ n : ℕ, n ≠ 0 → ∀ t ∈ T, ∃ s ∈ T, s ^ n = t) ∧
        (∀ n : ℕ, n ≠ 0 →
          {t : G.affinePoints (CommAlgCat.of F K) | t ∈ T ∧ t ^ n = 1}.Finite) ∧
        (∃ Δ₀ : Subgroup (K ≃ₐ[F] K), IsOpen (Δ₀ : Set (K ≃ₐ[F] K)) ∧
          ∀ Δ : Subgroup (K ≃ₐ[F] K), IsOpen (Δ : Set (K ≃ₐ[F] K)) → Δ ≤ Δ₀ →
          ∀ a : (K ≃ₐ[F] K) → G.affinePoints (CommAlgCat.of F K), IsLocallyConstant a →
            (∀ σ, a σ ∈ T) →
            (∀ δ ∈ Δ, ∀ ε ∈ Δ, a (δ * ε) = a δ * (c δ * δ • a ε * (c δ)⁻¹)) →
            ∃ t ∈ T, ∀ δ ∈ Δ, a δ = t⁻¹ * (c δ * δ • t * (c δ)⁻¹)) ∧
        (∀ b : (K ≃ₐ[F] K) → G.affinePoints (CommAlgCat.of F K), IsLocallyConstant b →
          (∀ σ τ, b (σ * τ) = b σ * (c σ * σ • b τ * (c σ)⁻¹)) →
          ∃ g : G.affinePoints (CommAlgCat.of F K),
            ∀ σ, g * b σ * (c σ * σ • g * (c σ)⁻¹)⁻¹ ∈ N)

end Langlands.Endoscopy.LocalDuality
