import Langlands.Endoscopy.LocalDuality.InnerFormH1FiniteStatement
import Langlands.GroupScheme.GaloisPointRational
import Langlands.GroupScheme.Torus.Maximal

/-! # A maximal torus of a twisted form, on `K`-points of `G` -/

noncomputable section

namespace Langlands.Endoscopy.LocalDuality

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme
open scoped _root_.CategoryTheory.MonObj

universe u

/-- A maximal `F`-torus of a twisted form, read on `K`-points of `G` (Serre, *Galois
cohomology*, III.4.3, proof of Lemma 6 and step (ii) of the proof of Theorem 4). Let `F` be a
field of characteristic `0` with separable closure `K`, `G` and `H` affine group schemes locally
of finite type over `F`, `e : H_K ≅ G_K` an isomorphism of group schemes over `K`, and
`c : Gal(K/F) → G(K)` such that the map of `e` on `K`-points carries `σ • h` to
`σ ⋆ g = c(σ) σ(g) c(σ)⁻¹`. Then some maximal torus `j : S → G_K` has a group of `K`-points
`T ⊆ G(K)` stable under `⋆` and satisfying Hilbert's Theorem 90 for `⋆` on all small open
subgroups of `Gal(K/F)`. In the source, `T` is the image under `e` of the `K`-points of a
maximal `F`-torus of `H`. -/
def TwistedFormStableTorusStatement : Prop :=
  ∀ (F K : Type u) [Field F] [Field K] [Algebra F K] [IsSepClosure F K] [CharZero F]
    (G H : GroupScheme (Spec (CommRingCat.of F))) [IsAffineHom G.X.hom]
    [LocallyOfFiniteType G.X.hom] [IsAffineHom H.X.hom] [LocallyOfFiniteType H.X.hom]
    (e : GaloisPointComparison.baseChanged F K H ≅ GaloisPointComparison.baseChanged F K G)
    (c : (K ≃ₐ[F] K) → G.affinePoints (CommAlgCat.of F K)),
    (∀ (σ : K ≃ₐ[F] K) (h : H.affinePoints (CommAlgCat.of F K)),
          GaloisPointComparison.baseChangeCoeffEquiv F K G (rationalPoints.map e.hom
            ((GaloisPointComparison.baseChangeCoeffEquiv F K H).symm (σ • h))) =
            c σ * σ • GaloisPointComparison.baseChangeCoeffEquiv F K G (rationalPoints.map e.hom
            ((GaloisPointComparison.baseChangeCoeffEquiv F K H).symm (h))) * (c σ)⁻¹) →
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
