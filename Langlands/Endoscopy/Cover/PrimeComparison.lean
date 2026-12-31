import Langlands.Endoscopy.Cover.ClassicalPrime
import Langlands.Endoscopy.Cover.StableDisplacement
import Langlands.Endoscopy.Cover.ChoiceComparison
import Langlands.Endoscopy.Cover.FinitePushout

/-! # The prime factor in a splitting and the comparison on all lifts -/

noncomputable section
open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open Langlands.Endoscopy.LocalDuality Langlands.Endoscopy.Data Langlands.Endoscopy.Parameter
open Langlands.Endoscopy.TransferFactor Langlands.GroupTheory
open scoped CategoryTheory.MonObj

namespace Langlands.Endoscopy.Cover
universe u v w r

section
variable {B A Y U Z : Type*} [Group B] [Group Y] [Group U] [Group Z]

/-- The cover function in coordinates given by a genuine splitting character. -/
def coverPrime [TopologicalSpace Y] (C : GroupExtension (rootsOfUnity 2 ℂ) Y B)
    (ψ : GenuineCharacter C.inl) (f : B → A → ℂ) (ε : ℂ) (y : Y) (δ : A) : ℂ :=
  ε * f (C.rightHom y) δ / (ψ.val y : ℂ)

/-- The same ordinary factor with the auxiliary character twist. -/
def auxiliaryPrime (P : GroupExtension Z U B) (ν : U →* ℂˣ)
    (f : B → A → ℂ) (ε : ℂ) (b : U) (δ : A) : ℂ := ε * f (P.rightHom b) δ * (ν b : ℂ)
end

/-- Comparison, descent and stable conjugacy in the ambient variable for the
quasi-split prime factor in splitting coordinates. -/
def PrimeComparisonStatement : Prop :=
  ∀ (F K : Type u) [Field F] [Field K] [Algebra F K] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [IsSepClosure F K] [CharZero F]
    (W : Type u) [Group W] [TopologicalSpace W] (L : TwistedMatrixLGroup W)
    (aL : W → ComplexGL L.n) (D D' : EndoscopicDatum L aL) (q : W →* (K ≃ₐ[F] K))
    (G H : GroupScheme (Spec (CommRingCat.of F))) [IsAffineHom G.X.hom] [IsAffineHom H.X.hom]
    [LocallyOfFiniteType G.X.hom] [LocallyOfFiniteType H.X.hom]
    (a₀ : AlgebraicFundamentalGroup.Choice F G) [IsAffineHom a₀.cover.X.hom]
    [LocallyOfFiniteType a₀.cover.X.hom] (d : GaloisPinningData F K a₀.cover)
    (dG : GaloisPinningData F K G) (dH : GaloisPinningData F K H)
    (ℓ : cocharacterLattice dH.toSplitPinning.torus →+ cocharacterLattice dG.toSplitPinning.torus)
    (pair : TorusPairingFamily F K W) (art : Subgroup W → W → Kˣ)
    (jH : PinnedDualTorus dH →* ComplexGL L.n) (s₀ sH : W → ComplexGL L.n),
    IsInverseDatum D D' → TransferFactor.Weil.IsQuasiSplitTransferData D' q a₀ d dG dH ℓ pair art jH s₀ sH →
    let f := classicalPrime D' q a₀ d dG dH ℓ pair art jH s₀ sH
    ∀ {Y : Type v} [Group Y] [TopologicalSpace Y] {U : Type w} [Group U] {Z : Type r} [Group Z]
      (C : GroupExtension (rootsOfUnity 2 ℂ) Y (affinePoints H (CommAlgCat.of F F)))
      (ψ : GenuineCharacter C.inl) (P : GroupExtension Z U (affinePoints H (CommAlgCat.of F F)))
      (lam : Z →* ℂˣ) (ν : U →* ℂˣ), ν.comp P.inl = lam⁻¹ →
      let μ₁ := comparisonTwist C P ψ.val.toMonoidHom ν
      let sign := (rootsOfUnity 2 ℂ).subtype
      IsComparingCharacter C P sign lam μ₁ ∧
      ∀ ε : ℂ,
        let X := coverPrime C ψ f ε
        let L₁ := auxiliaryPrime P ν f ε
        (∀ δ, (fun y => X y δ) ∈ antiGenuineSpace C sign ∧
          (fun y => X y δ) ∈ genuineSpace C sign ∧
          (fun b => L₁ b δ) ∈ antiGenuineSpace P lam) ∧
        (∀ (p : Pullback C.rightHom P.rightHom) δ,
          L₁ p.val.2 δ = X p.val.1 δ * (μ₁ p : ℂ)) ∧
        (∀ X' : Y → affinePoints G (CommAlgCat.of F F) → ℂ, (∀ (p : Pullback C.rightHom P.rightHom) δ,
          L₁ p.val.2 δ = X' p.val.1 δ * (μ₁ p : ℂ)) → X' = X) ∧
        ∀ γH δ c, IsStronglyRegularPoint F K δ →
          IsQuasiSplitChoice D' q a₀ d dG dH ℓ pair art jH s₀ sH γH δ c →
          let a := choiceWithTorus a₀ c.inclusion c.isMaximal
          ∃ κ : fixedDual (torusAction F K a.scTorus),
            κ.val = scRestriction F K a c.sT⁻¹ ∧
            ∀ δ' (x : affinePoints G (CommAlgCat.of F K)),
              x * GaloisPoint.extend F K G δ' * x⁻¹ = GaloisPoint.extend F K G δ →
              let paired := fun v : ℂˣ => ∃ b, IsStableDisplacement F K a c.image δ δ' b ∧
                HasTorusValue F K a.scTorus κ b v
              (∃! v, paired v) ∧ ∀ v, paired v →
                f γH δ' = (v : ℂ) * f γH δ ∧
                (∀ y, C.rightHom y = γH → X y δ' = (v : ℂ) * X y δ) ∧
                ∀ b, P.rightHom b = γH → L₁ b δ' = (v : ℂ) * L₁ b δ

end Langlands.Endoscopy.Cover
