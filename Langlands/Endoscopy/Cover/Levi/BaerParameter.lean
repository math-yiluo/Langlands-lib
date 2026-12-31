import Langlands.Endoscopy.Cover.Levi.Partition
import Langlands.Endoscopy.Cover.GenuineCorrespondence
import Langlands.GroupTheory.ExtensionPullback

/-! # The genuine torus correspondence and a Baer product -/

namespace Langlands.Endoscopy.Cover

open _root_.AlgebraicGeometry GroupScheme LocalDuality GroupTheory
open scoped Classical _root_.CategoryTheory.MonObj

universe u v r s w

/-- The product of parameters for arbitrary genuine characters, using a
single compatible χ-data normalization for the partition. -/
def LeviBaerParameterStatement : Prop :=
  ∀ {F K : Type u} [Field F] [Field K] [Algebra F K] [TopologicalSpace F] [TopologicalSpace K]
    {T : CommGroupScheme (Spec (CommRingCat.of F))}
    {I : Type r} {J : Type s} {R : Type v} [Finite I] [Finite J] [Finite R]
    (A : CoverDatum F K T I) (B : CoverDatum F K T J) (D : CoverDatum F K T R)
    (e : (I ⊕ J) ≃ R), A.IsPartition B D e →
    ∀ (U : A.TitsSystem) (V : B.TitsSystem) (P : D.TitsSystem)
      {W : Type w} [Group W] [TopologicalSpace W] (q : W →ₜ* (K ≃ₐ[F] K))
      (art : Subgroup W → W → Kˣ)
      (L : ordinaryCocycles (torusAction F K T) q →* (Lie.AffinePoints T.toGrp F →ₜ* ℂˣ))
      (C₁ : ∀ a, GenuineCharacter A.inl ≃ ParameterClasses (U.cocycle a) q)
      (C₂ : ∀ b, GenuineCharacter B.inl ≃ ParameterClasses (V.cocycle b) q)
      (C : ∀ p, GenuineCharacter D.inl ≃ ParameterClasses (P.cocycle p) q),
    U.IsCorrespondence q art L C₁ → V.IsCorrespondence q art L C₂ →
    P.IsCorrespondence q art L C →
    Nonempty (A.WeilChoice q) → Nonempty (B.WeilChoice q) →
    ∀ (m : Pullback A.projection B.projection →ₜ* D.DoubleCover), Function.Surjective m →
    (∀ y, D.projection (m y) = A.projection y.val.1) →
    ∀ (χ : R → Kˣ → ℂˣ), D.IsChi χ → D.IsContinuous χ →
    ∀ (α₀ : GenuineCharacter A.inl) (β₀ : GenuineCharacter B.inl) (θ₀ : GenuineCharacter D.inl),
    A.HasChiCharacter (fun i => χ (e (.inl i))) α₀ →
    B.HasChiCharacter (fun j => χ (e (.inr j))) β₀ → D.HasChiCharacter χ θ₀ →
    (∀ y, θ₀.val (m y) = α₀.val y.val.1 * β₀.val y.val.2) →
    ∀ a b p, A.IsGaugePartition B D e a b p →
    ∀ (α : GenuineCharacter A.inl) (β : GenuineCharacter B.inl)
      (φ : ParameterLift (U.cocycle a) q) (ψ : ParameterLift (V.cocycle b) q),
    C₁ a α = Quot.mk _ φ → C₂ b β = Quot.mk _ ψ →
    let prod := fun θ : GenuineCharacter D.inl =>
      ∀ y, θ.val (m y) = α.val y.val.1 * β.val y.val.2
    let r := fun w => (φ.val w).left * (ψ.val w).left
    (∃! θ, prod θ) ∧
    (∀ θ, prod θ ↔ ∃! ω : ParameterLift (P.cocycle p) q,
      C p θ = Quot.mk _ ω ∧ ∀ w, (ω.val w).left = r w) ∧
    ∀ θ p' (ω : ParameterLift (P.cocycle p') q), C p' θ = Quot.mk _ ω →
      (prod θ ↔ ∃ z : AnalyticDual (torusAction F K T), ∀ w,
        (ω.val w).left = z * (r w * D.gaugeChange p p' (q w)) * (q w • z⁻¹))

end Langlands.Endoscopy.Cover
