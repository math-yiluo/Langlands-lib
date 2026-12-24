import Langlands.Endoscopy.LocalDuality.InnerFormH1FiniteStatement
import Langlands.GroupScheme.GaloisPointRational
import Langlands.GroupScheme.Torus.Maximal

/-! # A maximal torus of `G_K` stable under the twisted Galois action -/

noncomputable section

namespace Langlands.Endoscopy.LocalDuality

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme
open scoped _root_.CategoryTheory.MonObj

universe u

/-- Existence of a maximal torus of the inner form, read on `K`-points of `G` (Serre,
*Galois cohomology*, III.4.3, proof of Lemma 6, citing Rosenlicht's theorem and Borel,
*Linear algebraic groups*, Theorem 18.2; and step (ii) of the proof of Theorem 4 for Hilbert's
Theorem 90 over a splitting field). Let `F` be a field of
characteristic `0` with separable closure `K`, `G` an affine algebraic group over `F`,
`z : Z → G` central and `c : Gal(K/F) → G(K)` locally constant with `c(στ)⁻¹ c(σ) σ(c(τ))` in the
image of `Z(K)`. Then some maximal torus `j : S → G_K` of the base change of `G` to `K` has a
group of `K`-points `T ⊆ G(K)` that is stable under `σ ⋆ g = c(σ) σ(g) c(σ)⁻¹`, and satisfies
Hilbert's Theorem 90 for `⋆` on all small open subgroups of `Gal(K/F)`: there is an open
subgroup `Δ₀` such that for every open subgroup `Δ ≤ Δ₀`, every locally constant `T`-valued `a`
satisfying the cocycle identity for `⋆` on `Δ` is a coboundary on `Δ`.

In the source, `T` is the group of `K`-points of a maximal `F`-torus of the inner form of `G`
defined by `c`, and `Δ₀` fixes a splitting field of that torus. -/
def InnerFormStableTorusStatement : Prop :=
  ∀ (F K : Type u) [Field F] [Field K] [Algebra F K] [IsSepClosure F K] [CharZero F]
    (G Z : GroupScheme (Spec (CommRingCat.of F))) [IsAffineHom G.X.hom]
    [LocallyOfFiniteType G.X.hom] (z : Z ⟶ G), IsCentral z →
    ∀ c : (K ≃ₐ[F] K) → G.affinePoints (CommAlgCat.of F K), IsLocallyConstant c →
      (∀ σ τ : K ≃ₐ[F] K, ∃ x : Z.affinePoints (CommAlgCat.of F K),
        Z.affinePointsTarget z (CommAlgCat.of F K) x = (c (σ * τ))⁻¹ * (c σ * σ • c τ)) →
      ∃ (S : CommGroupScheme (Spec (CommRingCat.of K)))
        (j : S.toGrp ⟶ GaloisPointComparison.baseChanged F K G)
        (T : Subgroup (G.affinePoints (CommAlgCat.of F K))),
        IsMaximalTorus j ∧
        (∀ x, x ∈ T ↔ ∃ s : rationalPoints S.toGrp,
          GaloisPointComparison.baseChangeCoeffEquiv F K G (rationalPoints.map j s) = x) ∧
        (∀ σ : K ≃ₐ[F] K, ∀ x ∈ T, c σ * σ • x * (c σ)⁻¹ ∈ T) ∧
        (∃ Δ₀ : Subgroup (K ≃ₐ[F] K), IsOpen (Δ₀ : Set (K ≃ₐ[F] K)) ∧
          ∀ Δ : Subgroup (K ≃ₐ[F] K), IsOpen (Δ : Set (K ≃ₐ[F] K)) → Δ ≤ Δ₀ →
          ∀ a : (K ≃ₐ[F] K) → G.affinePoints (CommAlgCat.of F K), IsLocallyConstant a →
            (∀ σ, a σ ∈ T) →
            (∀ δ ∈ Δ, ∀ ε ∈ Δ, a (δ * ε) = a δ * (c δ * δ • a ε * (c δ)⁻¹)) →
            ∃ t ∈ T, ∀ δ ∈ Δ, a δ = t⁻¹ * (c δ * δ • t * (c δ)⁻¹))

end Langlands.Endoscopy.LocalDuality
