import Langlands.Endoscopy.Rigid.TransferFactor
import Langlands.Endoscopy.Rigid.RefinedDatum
import Langlands.Endoscopy.TransferFactor.Whittaker
import Langlands.Endoscopy.TransferFactor.InnerForm

/-! # Statements: the Whittaker normalized factor (5.10) for rigid inner twists (Kaletha 2016)

The factor (5.10) built from the Whittaker normalized factor `Δ'_λ` of Kottwitz–Shelstad 2012,
(5.5.2), of the quasi-split group: it is independent of the choices, invariant under isomorphisms
of rigid inner twists, an absolute transfer factor for the inner form, and the trivial rigid inner
twist returns `Δ'_λ`. -/

noncomputable section

namespace Langlands.Endoscopy.Rigid

open TwistedConjugacy StableOrbit ProfiniteCohomology GaloisCohomology ClassFieldTheory.Local
open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme
open Langlands.Endoscopy.Parameter Langlands.Endoscopy.Generic Langlands.Endoscopy.Data
open Langlands.Endoscopy.TransferFactor
open scoped _root_.CategoryTheory.MonObj

universe u

/-- The trivial rigid inner twist and (5.10): let `F` be a `p`-adic field, `inv` its local
invariant, `(H, 𝓗, ṡ, η)` a refined endoscopic datum for `[Z → G]` refining `D`, and `Δ` the
Whittaker normalized factor `Δ'_λ = ε Δ'_0` of Kottwitz–Shelstad 2012, (5.5.2), i.e. the
Whittaker normalized factor of the datum `D' = (H, s⁻¹, η)` (`IsWhittakerNormalizedPrime`). Then
every value of (5.10) for the trivial rigid inner twist `(id, 1)` at `(γ, δ₀)`
(`IsRigidFactorValue'`) is `Δ(γ, δ₀)`. -/
def RigidWhittakerTrivialStatement : Prop :=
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
        ∀ (D' : StandardEndoscopicDatum L) (ε : ℂ)
          (Δ : affinePoints XH.G (CommAlgCat.of F F) → affinePoints XG.G (CommAlgCat.of F F) → ℂ),
          IsWhittakerNormalizedPrime D q a₀ dsc dG dH ℓ pair art jH s₀ sH v D' ε Δ →
          ∀ (gH : affinePoints XH.G (CommAlgCat.of F F))
            (δ₀ : affinePoints XG.G (CommAlgCat.of F F)) (w : ℂ),
            IsRigidFactorValue' iotaT hsurj XG hXG dG XH hXH dH ℓ s
              (RigidInnerTwist.trivial W XG.G XG.z) Δ gH δ₀ w → w = Δ gH δ₀

/-- Independence of (5.10) (Kaletha 2016, Proposition 5.6 for the factor (5.10)): with the
hypotheses of `RigidWhittakerTrivialStatement`, for every rigid inner twist `(ψ, z) : G → G'`
realized by `Z`, any two values of (5.10) at `(γ, δ')` agree. -/
def RigidWhittakerIndependenceStatement : Prop :=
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
        ∀ (D' : StandardEndoscopicDatum L) (ε : ℂ)
          (Δ : affinePoints XH.G (CommAlgCat.of F F) → affinePoints XG.G (CommAlgCat.of F F) → ℂ),
          IsWhittakerNormalizedPrime D q a₀ dsc dG dH ℓ pair art jH s₀ sH v D' ε Δ →
          ∀ (t : RigidInnerTwist W XG.G XG.z) (gH : affinePoints XH.G (CommAlgCat.of F F))
            (δ' : t.target.affinePoints (CommAlgCat.of F F)) (w w' : ℂ),
            IsRigidFactorValue' iotaT hsurj XG hXG dG XH hXH dH ℓ s t Δ gH δ' w →
            IsRigidFactorValue' iotaT hsurj XG hXG dG XH hXH dH ℓ s t Δ gH δ' w' → w = w'

/-- Invariance of (5.10) (Kaletha 2016, Proposition 5.6 for the factor (5.10)): a value of
(5.10) at `(γ, δ')` is also a value at `(γ, x δ' x⁻¹)` for every `x ∈ G'(F)`, and, for an
isomorphism `(f, g) : (ψ₁, z₁) → (ψ₂, z₂)` of rigid inner twists realized by `Z`, a value at
`(γ, f(δ'))` for `(ψ₂, z₂)`. No hypothesis on `Δ` is needed. -/
def RigidWhittakerInvarianceStatement : Prop :=
  ∀ (F K : Type u) [Field F] [CharZero F] [Field K] [Algebra F K] [IsSepClosure F K]
    [IsGalois F K] (W : UExtension F K) (iotaT : TorusFamily W)
    (hsurj : ∀ i : Level F K, Function.Surjective (levelProj (F := F) (K := K) i))
    (XG : ReductiveObject F) [IsAffineHom XG.G.X.hom] [LocallyOfFiniteType XG.G.X.hom]
    (hXG : XG.IsValid K) (dG : GaloisPinningData F K XG.G)
    (XH : ReductiveObject F) [IsAffineHom XH.G.X.hom] [LocallyOfFiniteType XH.G.X.hom]
    [IsAffineHom XH.Gbar.X.hom] (hXH : XH.IsValid K) (dH : GaloisPinningData F K XH.G)
    (ℓ : cocharacterLattice dH.toSplitPinning.torus →+
      cocharacterLattice dG.toSplitPinning.torus)
    (s : ReductiveDualPlus hXH)
    (Δ : affinePoints XH.G (CommAlgCat.of F F) → affinePoints XG.G (CommAlgCat.of F F) → ℂ)
    (gH : affinePoints XH.G (CommAlgCat.of F F)) (w : ℂ),
    (∀ (t : RigidInnerTwist W XG.G XG.z) (δ' x : t.target.affinePoints (CommAlgCat.of F F)),
      IsRigidFactorValue' iotaT hsurj XG hXG dG XH hXH dH ℓ s t Δ gH δ' w →
      IsRigidFactorValue' iotaT hsurj XG hXG dG XH hXH dH ℓ s t Δ gH (x * δ' * x⁻¹) w) ∧
    ∀ (t₁ t₂ : RigidInnerTwist W XG.G XG.z) (e : RigidInnerTwist.Iso t₁ t₂)
      (δ' : t₁.target.affinePoints (CommAlgCat.of F F)),
      IsRigidFactorValue' iotaT hsurj XG hXG dG XH hXH dH ℓ s t₁ Δ gH δ' w →
      IsRigidFactorValue' iotaT hsurj XG hXG dG XH hXH dH ℓ s t₂ Δ gH
        (t₁.target.affinePointsTarget e.hom.hom (CommAlgCat.of F F) δ') w

/-- (5.10) is an absolute transfer factor for `G'` in the convention `Δ'` (Kaletha 2016,
Proposition 5.6 and §5.4): with the hypotheses of `RigidWhittakerTrivialStatement`, let
`(ψ, z) : G → G'` be a rigid inner twist realized by `Z` and `u : Γ → G_sc(K)` a cochain
realizing `ψ⁻¹` (`IsInnerTwistCochain`). For values `w₁`, `w₂` of (5.10) at `(γ₁, δ'₁)`,
`(γ₂, δ'₂)` and a value `r` of the relative factor `Δ(γ₁, δ'₁; γ₂, δ'₂)` of Langlands–Shelstad
(3.7) for `G'` and the datum `D' = (H, s⁻¹, η)` (`IsInnerFormRelativeFactorValue`; this is the
relative factor `Δ'` of Kottwitz–Shelstad 2012, §5.1), `w₁ = w₂ · r`. -/
def RigidWhittakerTransferStatement : Prop :=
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
        ∀ (D' : StandardEndoscopicDatum L) (ε : ℂ)
          (Δ : affinePoints XH.G (CommAlgCat.of F F) → affinePoints XG.G (CommAlgCat.of F F) → ℂ),
          IsWhittakerNormalizedPrime D q a₀ dsc dG dH ℓ pair art jH s₀ sH v D' ε Δ →
          ∀ (t : RigidInnerTwist W XG.G XG.z)
            (u : (K ≃ₐ[F] K) → affinePoints a₀.cover (CommAlgCat.of F K)),
            IsInnerTwistCochain F K a₀ (isoPoints t.iso).symm u →
            ∀ (γ₁ : affinePoints XH.G (CommAlgCat.of F F))
              (δ₁ : t.target.affinePoints (CommAlgCat.of F F))
              (γ₂ : affinePoints XH.G (CommAlgCat.of F F))
              (δ₂ : t.target.affinePoints (CommAlgCat.of F F)) (w₁ w₂ r : ℂ),
              IsRigidFactorValue' iotaT hsurj XG hXG dG XH hXH dH ℓ s t Δ γ₁ δ₁ w₁ →
              IsRigidFactorValue' iotaT hsurj XG hXG dG XH hXH dH ℓ s t Δ γ₂ δ₂ w₂ →
              IsInnerFormRelativeFactorValue D' q a₀ dsc dG dH ℓ pair art jH s₀ sH v
                (isoPoints t.iso).symm u γ₁ δ₁ γ₂ δ₂ r →
              w₁ = w₂ * r

end Langlands.Endoscopy.Rigid
