import Langlands.Endoscopy.TransferFactor.InnerForm
import Langlands.Endoscopy.TransferFactor.RelativeStatements
import Langlands.GroupScheme.AffinePointBaseChangeSmooth

/-! # Statements on the relative transfer factor of an inner form

Langlands–Shelstad, *On the definition of transfer factors* (1987), Theorem 3.7.A and Lemmas
4.1.A and 4.1.C, for `γ_G`, `γ̄_G` in an inner form `G'` of the quasi-split group `G`, with the
relative factor `IsInnerFormRelativeFactorValue`, and the compatibility of that factor with the
quasi-split relative factor `IsRelativeFactorValue` when `G' = G`. Only the statements are given.
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false

open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open Langlands.Endoscopy.LocalDuality Langlands.Endoscopy.Data Langlands.Endoscopy.Parameter
open scoped CategoryTheory.MonObj

namespace Langlands.Endoscopy.TransferFactor

universe u

section Algebraic

variable (F K : Type u) [Field F] [Field K] [Algebra F K]

/-- The isomorphism `ψ : G'(K) ≃ G(K)` is the map on `K`-points of an isomorphism
`G'_K ≅ G_K` of group schemes over `K`. -/
def IsBaseChangePointIso {G G' : GroupScheme (Spec (CommRingCat.of F))}
    (ψ : affinePoints G' (CommAlgCat.of F K) ≃* affinePoints G (CommAlgCat.of F K)) : Prop :=
  ∃ φ : (GroupScheme.baseChange (Spec.algebraMap F K)).obj G' ≅
      (GroupScheme.baseChange (Spec.algebraMap F K)).obj G,
    ∀ x, affinePointsBaseChangeMulEquiv F K K G (ψ x) =
      affinePointsTarget _ φ.hom (CommAlgCat.of K K) (affinePointsBaseChangeMulEquiv F K K G' x)

end Algebraic

/-- Langlands–Shelstad, Theorem 3.7.A, for an inner form: for strongly regular `γ_G, γ̄_G ∈ G'(F)`,
the relative factor `Δ(γ_H, γ_G; γ̄_H, γ̄_G)` does not depend on the admissible embeddings, the
`a`-data, the χ-data, the torus `U` with its maps, or the cochain `u` realizing the inner twist
`ψ`. -/
def InnerFormRelativeFactorIndependenceStatement : Prop :=
  ∀ (F K : Type u) [Field F] [Field K] [Algebra F K] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [IsSepClosure F K]
    (W : Type u) [Group W] [TopologicalSpace W] (L : TwistedMatrixLGroup W)
    (aL : W → ComplexGL L.n) (D : EndoscopicDatum L aL) (q : W →* (K ≃ₐ[F] K))
    (G G' H : GroupScheme (Spec (CommRingCat.of F))) [IsAffineHom G.X.hom]
    [IsAffineHom G'.X.hom] [IsAffineHom H.X.hom]
    [LocallyOfFiniteType G.X.hom] [LocallyOfFiniteType H.X.hom]
    (a₀ : AlgebraicFundamentalGroup.Choice F G) [IsAffineHom a₀.cover.X.hom]
    [LocallyOfFiniteType a₀.cover.X.hom] (dsc : GaloisPinningData F K a₀.cover)
    (dG : GaloisPinningData F K G) (dH : GaloisPinningData F K H)
    (ℓ : cocharacterLattice dH.toSplitPinning.torus →+
      cocharacterLattice dG.toSplitPinning.torus)
    (pair : TorusPairingFamily F K W) (art : Subgroup W → W → Kˣ)
    (jH : PinnedDualTorus dH →* ComplexGL L.n) (s₀ sH : W → ComplexGL L.n)
    (v : AbsoluteValue F ℝ)
    (ψ : affinePoints G' (CommAlgCat.of F K) ≃* affinePoints G (CommAlgCat.of F K))
    (u u' : (K ≃ₐ[F] K) → affinePoints a₀.cover (CommAlgCat.of F K)),
    IsQuasiSplitTransferData D q a₀ dsc dG dH ℓ pair art jH s₀ sH →
    IsBaseChangePointIso F K ψ →
    ∀ (γH γH' : affinePoints H (CommAlgCat.of F F))
      (γG γG' : affinePoints G' (CommAlgCat.of F F)) (r r' : ℂ),
      IsStronglyRegularPoint F K γG → IsStronglyRegularPoint F K γG' →
      IsInnerFormRelativeFactorValue D q a₀ dsc dG dH ℓ pair art jH s₀ sH v ψ u
        γH γG γH' γG' r →
      IsInnerFormRelativeFactorValue D q a₀ dsc dG dH ℓ pair art jH s₀ sH v ψ u'
        γH γG γH' γG' r' →
      r = r'

/-- Langlands–Shelstad, Lemma 4.1.A, for an inner form: for strongly regular
`γ_G¹, γ_G², γ_G³ ∈ G'(F)`,
`Δ(γ_H¹, γ_G¹; γ_H², γ_G²) Δ(γ_H², γ_G²; γ_H³, γ_G³) = Δ(γ_H¹, γ_G¹; γ_H³, γ_G³)`. -/
def InnerFormRelativeFactorTransitivityStatement : Prop :=
  ∀ (F K : Type u) [Field F] [Field K] [Algebra F K] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [IsSepClosure F K]
    (W : Type u) [Group W] [TopologicalSpace W] (L : TwistedMatrixLGroup W)
    (aL : W → ComplexGL L.n) (D : EndoscopicDatum L aL) (q : W →* (K ≃ₐ[F] K))
    (G G' H : GroupScheme (Spec (CommRingCat.of F))) [IsAffineHom G.X.hom]
    [IsAffineHom G'.X.hom] [IsAffineHom H.X.hom]
    [LocallyOfFiniteType G.X.hom] [LocallyOfFiniteType H.X.hom]
    (a₀ : AlgebraicFundamentalGroup.Choice F G) [IsAffineHom a₀.cover.X.hom]
    [LocallyOfFiniteType a₀.cover.X.hom] (dsc : GaloisPinningData F K a₀.cover)
    (dG : GaloisPinningData F K G) (dH : GaloisPinningData F K H)
    (ℓ : cocharacterLattice dH.toSplitPinning.torus →+
      cocharacterLattice dG.toSplitPinning.torus)
    (pair : TorusPairingFamily F K W) (art : Subgroup W → W → Kˣ)
    (jH : PinnedDualTorus dH →* ComplexGL L.n) (s₀ sH : W → ComplexGL L.n)
    (v : AbsoluteValue F ℝ)
    (ψ : affinePoints G' (CommAlgCat.of F K) ≃* affinePoints G (CommAlgCat.of F K))
    (u : (K ≃ₐ[F] K) → affinePoints a₀.cover (CommAlgCat.of F K)),
    IsQuasiSplitTransferData D q a₀ dsc dG dH ℓ pair art jH s₀ sH →
    IsBaseChangePointIso F K ψ →
    ∀ (γH₁ γH₂ γH₃ : affinePoints H (CommAlgCat.of F F))
      (γG₁ γG₂ γG₃ : affinePoints G' (CommAlgCat.of F F)) (r₁₂ r₂₃ r₁₃ : ℂ),
      IsStronglyRegularPoint F K γG₁ → IsStronglyRegularPoint F K γG₂ →
      IsStronglyRegularPoint F K γG₃ →
      IsInnerFormRelativeFactorValue D q a₀ dsc dG dH ℓ pair art jH s₀ sH v ψ u
        γH₁ γG₁ γH₂ γG₂ r₁₂ →
      IsInnerFormRelativeFactorValue D q a₀ dsc dG dH ℓ pair art jH s₀ sH v ψ u
        γH₂ γG₂ γH₃ γG₃ r₂₃ →
      IsInnerFormRelativeFactorValue D q a₀ dsc dG dH ℓ pair art jH s₀ sH v ψ u
        γH₁ γG₁ γH₃ γG₃ r₁₃ →
      r₁₂ * r₂₃ = r₁₃

/-- Langlands–Shelstad, Lemma 4.1.C, for an inner form, in relative form: for strongly regular
`γ_G, γ̄_G ∈ G'(F)`, the relative factor `Δ(γ_H, γ_G; γ̄_H, γ̄_G)` is unchanged when `γ_H` is
replaced by a stable conjugate (conjugate under `H(K)`) and `γ_G` by a `G'(F)`-conjugate. -/
def InnerFormRelativeFactorConjugacyStatement : Prop :=
  ∀ (F K : Type u) [Field F] [Field K] [Algebra F K] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [IsSepClosure F K]
    (W : Type u) [Group W] [TopologicalSpace W] (L : TwistedMatrixLGroup W)
    (aL : W → ComplexGL L.n) (D : EndoscopicDatum L aL) (q : W →* (K ≃ₐ[F] K))
    (G G' H : GroupScheme (Spec (CommRingCat.of F))) [IsAffineHom G.X.hom]
    [IsAffineHom G'.X.hom] [IsAffineHom H.X.hom]
    [LocallyOfFiniteType G.X.hom] [LocallyOfFiniteType H.X.hom]
    (a₀ : AlgebraicFundamentalGroup.Choice F G) [IsAffineHom a₀.cover.X.hom]
    [LocallyOfFiniteType a₀.cover.X.hom] (dsc : GaloisPinningData F K a₀.cover)
    (dG : GaloisPinningData F K G) (dH : GaloisPinningData F K H)
    (ℓ : cocharacterLattice dH.toSplitPinning.torus →+
      cocharacterLattice dG.toSplitPinning.torus)
    (pair : TorusPairingFamily F K W) (art : Subgroup W → W → Kˣ)
    (jH : PinnedDualTorus dH →* ComplexGL L.n) (s₀ sH : W → ComplexGL L.n)
    (v : AbsoluteValue F ℝ)
    (ψ : affinePoints G' (CommAlgCat.of F K) ≃* affinePoints G (CommAlgCat.of F K))
    (u : (K ≃ₐ[F] K) → affinePoints a₀.cover (CommAlgCat.of F K)),
    IsQuasiSplitTransferData D q a₀ dsc dG dH ℓ pair art jH s₀ sH →
    IsBaseChangePointIso F K ψ →
    ∀ (γH γH₁ γH' : affinePoints H (CommAlgCat.of F F))
      (γG γG₁ γG' : affinePoints G' (CommAlgCat.of F F)) (r r₁ : ℂ),
      IsStronglyRegularPoint F K γG → IsStronglyRegularPoint F K γG' →
      (∃ h : affinePoints H (CommAlgCat.of F K),
        GaloisPoint.extend F K H γH₁ = h * GaloisPoint.extend F K H γH * h⁻¹) →
      (∃ g : affinePoints G' (CommAlgCat.of F F), γG₁ = g * γG * g⁻¹) →
      IsInnerFormRelativeFactorValue D q a₀ dsc dG dH ℓ pair art jH s₀ sH v ψ u
        γH γG γH' γG' r →
      IsInnerFormRelativeFactorValue D q a₀ dsc dG dH ℓ pair art jH s₀ sH v ψ u
        γH₁ γG₁ γH' γG' r₁ →
      r = r₁

/-- Compatibility with the quasi-split case (Langlands–Shelstad (3.7)): for `G' = G`, the identity
twist `ψ` and the trivial cochain `u`, the relative factor of the inner form at strongly regular
`γ_G, γ̄_G ∈ G(F)` equals the quasi-split relative factor `Δ_0(γ_H, γ_G) / Δ_0(γ̄_H, γ̄_G)`. -/
def InnerFormQuasiSplitCompatibilityStatement : Prop :=
  ∀ (F K : Type u) [Field F] [Field K] [Algebra F K] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [IsSepClosure F K]
    (W : Type u) [Group W] [TopologicalSpace W] (L : TwistedMatrixLGroup W)
    (aL : W → ComplexGL L.n) (D : EndoscopicDatum L aL) (q : W →* (K ≃ₐ[F] K))
    (G H : GroupScheme (Spec (CommRingCat.of F))) [IsAffineHom G.X.hom] [IsAffineHom H.X.hom]
    [LocallyOfFiniteType G.X.hom] [LocallyOfFiniteType H.X.hom]
    (a₀ : AlgebraicFundamentalGroup.Choice F G) [IsAffineHom a₀.cover.X.hom]
    [LocallyOfFiniteType a₀.cover.X.hom] (dsc : GaloisPinningData F K a₀.cover)
    (dG : GaloisPinningData F K G) (dH : GaloisPinningData F K H)
    (ℓ : cocharacterLattice dH.toSplitPinning.torus →+
      cocharacterLattice dG.toSplitPinning.torus)
    (pair : TorusPairingFamily F K W) (art : Subgroup W → W → Kˣ)
    (jH : PinnedDualTorus dH →* ComplexGL L.n) (s₀ sH : W → ComplexGL L.n)
    (v : AbsoluteValue F ℝ),
    IsQuasiSplitTransferData D q a₀ dsc dG dH ℓ pair art jH s₀ sH →
    ∀ (γH γH' : affinePoints H (CommAlgCat.of F F))
      (γG γG' : affinePoints G (CommAlgCat.of F F)) (r r' : ℂ),
      IsStronglyRegularPoint F K γG → IsStronglyRegularPoint F K γG' →
      IsInnerFormRelativeFactorValue D q a₀ dsc dG dH ℓ pair art jH s₀ sH v
        (MulEquiv.refl (affinePoints G (CommAlgCat.of F K))) (fun _ => 1)
        γH γG γH' γG' r →
      IsRelativeFactorValue D q a₀ dsc dG dH ℓ pair art jH s₀ sH v γH γG γH' γG' r' →
      r = r'

end Langlands.Endoscopy.TransferFactor
