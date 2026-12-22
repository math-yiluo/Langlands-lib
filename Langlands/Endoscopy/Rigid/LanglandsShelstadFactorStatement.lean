import Langlands.Endoscopy.Rigid.TransferFactor
import Langlands.Endoscopy.Rigid.RefinedDatum
import Langlands.Endoscopy.TransferFactor.RelativeStatements
import Langlands.Endoscopy.TransferFactor.InnerForm

/-! # Statements: the normalized factor (5.1) for the Langlands–Shelstad factor (Kaletha 2016, §5.3)

The factor (5.1) built from a transfer factor of Langlands–Shelstad (3.7) for the quasi-split
group: the trivial rigid inner twist returns it, and for every rigid inner twist (5.1) is an
absolute transfer factor for the inner form (Proposition 5.6). -/

noncomputable section

namespace Langlands.Endoscopy.Rigid

open TwistedConjugacy StableOrbit ProfiniteCohomology GaloisCohomology ClassFieldTheory.Local
open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme
open Langlands.Endoscopy.Parameter Langlands.Endoscopy.Generic Langlands.Endoscopy.Data
open Langlands.Endoscopy.TransferFactor
open scoped _root_.CategoryTheory.MonObj

universe u

/-- Specialization to the trivial rigid inner twist: let `F` be a `p`-adic field, `inv` the local
invariant `Local.invariant F K` of its given valuation and topology (the invariant also used by
`Δ_III₁`), `(H, 𝓗, ṡ, η)`
a refined endoscopic datum for `[Z → G]` refining `D`, and `Δ` a transfer factor for the
quasi-split group `G` and `D` in the normalization of Langlands–Shelstad (3.7)
(`IsTransferFactorAt`, for fixed data satisfying `IsQuasiSplitTransferData` and a normalizing
pair admitting admissible choices). Then `Δ` transforms under stable conjugacy by the rigid
pairing (`IsRigidStableFactor`): the normalized factor (5.1) of the trivial rigid inner twist
`(id, 1)` is `Δ`. This combines Langlands–Shelstad §3.4 with Kaletha's Theorem 4.8, as in the
proof of Proposition 5.6. -/
def RigidFactorTrivialStatement : Prop :=
  ∀ (F K : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [CharZero F] [Field K] [Algebra F K] [IsSepClosure F K] [IsGalois F K]
    (inv : cohomology (unitsModule F K) 2 → RationalModIntegers),
    (∀ y, inv y = Langlands.GaloisCohomology.Local.invariant F K y) →
    ∀ (W : UExtension F K), W.IsCanonical inv →
    ∀ iotaT : TorusFamily W, IsKalethaTorusFamily inv W iotaT →
    ∀ (hsurj : ∀ i : Level F K, Function.Surjective (levelProj (F := F) (K := K) i))
      (WF : Type u) [Group WF] [TopologicalSpace WF] (L : MatrixLGroup WF)
      (D : StandardEndoscopicDatum L) (q : WF →* (K ≃ₐ[F] K))
      (XG : ReductiveObject F) [IsAffineHom XG.G.X.hom] [LocallyOfFiniteType XG.G.X.hom]
      (hXG : XG.IsValid K) (dG : GaloisPinningData F K XG.G)
      (jG : PinnedDualTorus dG →* ComplexGL L.n)
      (xG : dG.rootIndex → Multiplicative ℂ →* ComplexGL L.n)
      (XH : ReductiveObject F) [IsAffineHom XH.G.X.hom] [LocallyOfFiniteType XH.G.X.hom]
      [IsAffineHom XH.Gbar.X.hom] (hXH : XH.IsValid K) (dH : GaloisPinningData F K XH.G)
      (jH : PinnedDualTorus dH →* ComplexGL L.n)
      (xH : dH.rootIndex → Multiplicative ℂ →* ComplexGL L.n)
      (ℓ : cocharacterLattice dH.toSplitPinning.torus →+
        cocharacterLattice dG.toSplitPinning.torus)
      (ζ : XG.Z ≅ XH.Z) (s : ReductiveDualPlus hXH),
      IsRefinedEndoscopicDatum D q XG dG jG xG XH hXH dH jH xH ℓ ζ s →
      ∀ (a₀ : AlgebraicFundamentalGroup.Choice F XG.G) [IsAffineHom a₀.cover.X.hom]
        [LocallyOfFiniteType a₀.cover.X.hom] (dsc : GaloisPinningData F K a₀.cover)
        (pair : TorusPairingFamily F K WF) (art : Subgroup WF → WF → Kˣ)
        (s₀ sH : WF → ComplexGL L.n) (v : AbsoluteValue F ℝ),
        IsQuasiSplitTransferData D q a₀ dsc dG dH ℓ pair art jH s₀ sH →
        ∀ (Δ : affinePoints XH.G (CommAlgCat.of F F) → affinePoints XG.G (CommAlgCat.of F F) → ℂ)
          (γH : affinePoints XH.G (CommAlgCat.of F F)) (γG : affinePoints XG.G (CommAlgCat.of F F)),
          (∃ c, IsQuasiSplitChoice D q a₀ dsc dG dH ℓ pair art jH s₀ sH γH γG c) →
          IsTransferFactorAt D q a₀ dsc dG dH ℓ pair art jH s₀ sH v Δ γH γG →
          IsRigidStableFactor iotaT hsurj XG hXG dG XH hXH dH ℓ s Δ

/-- The normalized factor (5.1) is an absolute transfer factor for `G'` (Kaletha 2016,
Proposition 5.6): with the hypotheses of `RigidFactorTrivialStatement`, let `(ψ, z) : G → G'` be a
rigid inner twist realized by `Z` and `u : Γ → G_sc(K)` a cochain realizing the inner twist
`ψ⁻¹ : G'_K → G_K` in the sense of Langlands–Shelstad §3.4 (`IsInnerTwistCochain`; then `u(σ)` and
`z(w)` induce the same inner automorphism for `w ↦ σ`). For related pairs `(γ₁, δ'₁)`,
`(γ₂, δ'₂)` with `δ'ᵢ ∈ G'(F)`, values `v₁`, `v₂` of (5.1) and a value `r` of the relative factor
`Δ(γ₁, δ'₁; γ₂, δ'₂)` of Langlands–Shelstad (3.7) for `G'` (`IsInnerFormRelativeFactorValue`),
`v₁ = v₂ · r`. -/
def RigidFactorTransferStatement : Prop :=
  ∀ (F K : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [CharZero F] [Field K] [Algebra F K] [IsSepClosure F K] [IsGalois F K]
    (inv : cohomology (unitsModule F K) 2 → RationalModIntegers),
    (∀ y, inv y = Langlands.GaloisCohomology.Local.invariant F K y) →
    ∀ (W : UExtension F K), W.IsCanonical inv →
    ∀ iotaT : TorusFamily W, IsKalethaTorusFamily inv W iotaT →
    ∀ (hsurj : ∀ i : Level F K, Function.Surjective (levelProj (F := F) (K := K) i))
      (WF : Type u) [Group WF] [TopologicalSpace WF] (L : MatrixLGroup WF)
      (D : StandardEndoscopicDatum L) (q : WF →* (K ≃ₐ[F] K))
      (XG : ReductiveObject F) [IsAffineHom XG.G.X.hom] [LocallyOfFiniteType XG.G.X.hom]
      (hXG : XG.IsValid K) (dG : GaloisPinningData F K XG.G)
      (jG : PinnedDualTorus dG →* ComplexGL L.n)
      (xG : dG.rootIndex → Multiplicative ℂ →* ComplexGL L.n)
      (XH : ReductiveObject F) [IsAffineHom XH.G.X.hom] [LocallyOfFiniteType XH.G.X.hom]
      [IsAffineHom XH.Gbar.X.hom] (hXH : XH.IsValid K) (dH : GaloisPinningData F K XH.G)
      (jH : PinnedDualTorus dH →* ComplexGL L.n)
      (xH : dH.rootIndex → Multiplicative ℂ →* ComplexGL L.n)
      (ℓ : cocharacterLattice dH.toSplitPinning.torus →+
        cocharacterLattice dG.toSplitPinning.torus)
      (ζ : XG.Z ≅ XH.Z) (s : ReductiveDualPlus hXH),
      IsRefinedEndoscopicDatum D q XG dG jG xG XH hXH dH jH xH ℓ ζ s →
      ∀ (a₀ : AlgebraicFundamentalGroup.Choice F XG.G) [IsAffineHom a₀.cover.X.hom]
        [LocallyOfFiniteType a₀.cover.X.hom] (dsc : GaloisPinningData F K a₀.cover)
        (pair : TorusPairingFamily F K WF) (art : Subgroup WF → WF → Kˣ)
        (s₀ sH : WF → ComplexGL L.n) (v : AbsoluteValue F ℝ),
        IsQuasiSplitTransferData D q a₀ dsc dG dH ℓ pair art jH s₀ sH →
        ∀ (Δ : affinePoints XH.G (CommAlgCat.of F F) → affinePoints XG.G (CommAlgCat.of F F) → ℂ)
          (γH : affinePoints XH.G (CommAlgCat.of F F)) (γG : affinePoints XG.G (CommAlgCat.of F F)),
          (∃ c, IsQuasiSplitChoice D q a₀ dsc dG dH ℓ pair art jH s₀ sH γH γG c) →
          IsTransferFactorAt D q a₀ dsc dG dH ℓ pair art jH s₀ sH v Δ γH γG →
          ∀ (t : RigidInnerTwist W XG.G XG.z)
            (u : (K ≃ₐ[F] K) → affinePoints a₀.cover (CommAlgCat.of F K)),
            IsInnerTwistCochain F K a₀ (isoPoints t.iso).symm u →
            ∀ (γ₁ : affinePoints XH.G (CommAlgCat.of F F))
              (δ₁ : t.target.affinePoints (CommAlgCat.of F F))
              (γ₂ : affinePoints XH.G (CommAlgCat.of F F))
              (δ₂ : t.target.affinePoints (CommAlgCat.of F F)) (v₁ v₂ r : ℂ),
              IsRigidFactorValue iotaT hsurj XG hXG dG XH hXH dH ℓ s t Δ γ₁ δ₁ v₁ →
              IsRigidFactorValue iotaT hsurj XG hXG dG XH hXH dH ℓ s t Δ γ₂ δ₂ v₂ →
              IsInnerFormRelativeFactorValue D q a₀ dsc dG dH ℓ pair art jH s₀ sH v
                (isoPoints t.iso).symm u γ₁ δ₁ γ₂ δ₂ r →
              v₁ = v₂ * r

end Langlands.Endoscopy.Rigid
