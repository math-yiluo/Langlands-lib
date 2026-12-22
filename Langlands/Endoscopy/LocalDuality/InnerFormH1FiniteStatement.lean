import Langlands.Endoscopy.LocalDuality.TorusCup

/-! # Finiteness of Galois cohomology of inner forms over local fields (Borel–Serre) -/

noncomputable section

namespace Langlands.Endoscopy.LocalDuality

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme
open scoped _root_.CategoryTheory.MonObj

universe u

/-- Borel–Serre for inner forms over a local field of characteristic `0` (Serre, *Galois
cohomology*, III.4.3, Theorem 4; Platonov–Rapinchuk, Theorem 6.14). Let `F` be a finite
extension of `ℚ_p`, `ℝ` or `ℂ`, with separable closure `K` and `Γ = Gal(K/F)`, let `G` be an
affine algebraic group over `F`, `z : Z → G` central, and `c : Γ → G(K)` locally constant with
`c(στ)⁻¹ c(σ) σ(c(τ))` in the image of `Z(K)`. Then `σ ⋆ g = c(σ) σ(g) c(σ)⁻¹` is the Galois
action on the `K`-points of the inner form of `G` defined by the image of `c` modulo `Z`, and its
locally constant `1`-cocycles `b(στ) = b(σ) (σ ⋆ b(τ))` fall into finitely many classes for
`b ∼ (σ ↦ g⁻¹ b(σ) (σ ⋆ g))`: there are functions `r 0, …, r (n - 1)` such that every such
cocycle is equivalent to one of them. -/
def InnerFormH1FiniteStatement : Prop :=
  ∀ (F K : Type u) [Field F] [Field K] [Algebra F K] [IsSepClosure F K],
    ((∃ (v : ValuativeRel F) (t : TopologicalSpace F),
        @IsNonarchimedeanLocalField F _ v t ∧ CharZero F) ∨
      Nonempty (F ≃+* ℝ) ∨ Nonempty (F ≃+* ℂ)) →
    ∀ (G Z : GroupScheme (Spec (CommRingCat.of F))) [IsAffineHom G.X.hom]
      [LocallyOfFiniteType G.X.hom] (z : Z ⟶ G), IsCentral z →
    ∀ c : (K ≃ₐ[F] K) → G.affinePoints (CommAlgCat.of F K), IsLocallyConstant c →
      (∀ σ τ : K ≃ₐ[F] K, ∃ x : Z.affinePoints (CommAlgCat.of F K),
        Z.affinePointsTarget z (CommAlgCat.of F K) x = (c (σ * τ))⁻¹ * (c σ * σ • c τ)) →
      ∃ (n : ℕ) (r : Fin n → (K ≃ₐ[F] K) → G.affinePoints (CommAlgCat.of F K)),
        ∀ b : (K ≃ₐ[F] K) → G.affinePoints (CommAlgCat.of F K), IsLocallyConstant b →
          (∀ σ τ, b (σ * τ) = b σ * (c σ * σ • b τ * (c σ)⁻¹)) →
          ∃ (i : Fin n) (g : G.affinePoints (CommAlgCat.of F K)),
            ∀ σ, b σ = g⁻¹ * r i σ * (c σ * σ • g * (c σ)⁻¹)

end Langlands.Endoscopy.LocalDuality
