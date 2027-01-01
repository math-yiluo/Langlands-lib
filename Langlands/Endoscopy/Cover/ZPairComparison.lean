import Langlands.Endoscopy.Cover.AuxiliaryFactor
import Langlands.Endoscopy.Cover.PrimeComparison
import Langlands.Endoscopy.Cover.WeilTorus

/-! # The prime comparison on the fibre product for a z-pair -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Endoscopy.Cover

open Langlands.GroupScheme Langlands.GroupScheme.AlgebraicFundamentalGroup Langlands.GroupTheory
open Data Parameter Generic TransferFactor TwistedTransferFactor LocalDuality
open TwistedTransferFactor.CentreLattice TwistedTransferFactor.ZPair

/-- The comparison on all pairs of lifts, including the two central laws and
uniqueness of the function on the double cover. -/
def IsPrimeDescent {B A Y U Z : Type} [Group B] [Group Y] [Group U] [Group Z]
    (C : GroupExtension (rootsOfUnity 2 ℂ) Y B) (P : GroupExtension Z U B) (lam : Z →* ℂˣ)
    (μ₁ : Pullback C.rightHom P.rightHom →* ℂˣ) (X : Y → A → ℂ) (L₁ : U → A → ℂ) : Prop :=
  let sign := (rootsOfUnity 2 ℂ).subtype
  (∀ δ, (fun y => X y δ) ∈ antiGenuineSpace C sign ∧
    (fun y => X y δ) ∈ genuineSpace C sign ∧ (fun b => L₁ b δ) ∈ antiGenuineSpace P lam) ∧
  (∀ (p : Pullback C.rightHom P.rightHom) δ, L₁ p.val.2 δ = X p.val.1 δ * (μ₁ p : ℂ)) ∧
  ∀ X' : Y → A → ℂ, (∀ (p : Pullback C.rightHom P.rightHom) δ,
    L₁ p.val.2 δ = X' p.val.1 δ * (μ₁ p : ℂ)) → X' = X

/-- Compare the auxiliary four-term factor for the correction extracted from
an actual z-pair with the cover function in ordinary splitting coordinates.
The cochain at the twisted section projects to the inverse auxiliary parameter. -/
def ZPairComparisonStatement : Prop :=
  ∀ (F K : Type) [Field F] [Field K] [Algebra F K] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [IsSepClosure F K] [CharZero F]
    (W : Type) [Group W] [TopologicalSpace W] [IsTopologicalGroup W] (L : TwistedMatrixLGroup W)
    (aL : W → ComplexGL L.n) (D D' : EndoscopicDatum L aL) (q : W →ₜ* (K ≃ₐ[F] K))
    (G H : GroupScheme (Spec (CommRingCat.of F))) [IsAffineHom G.X.hom] [IsAffineHom H.X.hom]
    [LocallyOfFiniteType G.X.hom] [LocallyOfFiniteType H.X.hom]
    (a₀ : Choice F G) [IsAffineHom a₀.cover.X.hom]
    [LocallyOfFiniteType a₀.cover.X.hom] (d : GaloisPinningData F K a₀.cover)
    (dG : GaloisPinningData F K G) (dH : GaloisPinningData F K H)
    (ℓ : cocharacterLattice dH.toSplitPinning.torus →+ cocharacterLattice dG.toSplitPinning.torus)
    (pair : TorusPairingFamily F K W) (art : Subgroup W → W → Kˣ)
    (jH : PinnedDualTorus dH →* ComplexGL L.n) (s₀ sH : W → ComplexGL L.n),
    IsInverseDatum D D' →
    TransferFactor.Weil.IsQuasiSplitTransferData D' q.toMonoidHom a₀ d dG dH ℓ pair art jH s₀ sH →
    ∀ (Z : ZExtension H) (J : MatrixLGroup W) (R : DualRealization D K Z J),
      IsClosed (J.dual : Set (ComplexGL J.n)) → RespectsGalois R q.toMonoidHom →
      (∀ w (h k : (source D).ker), sH w * matrix D h.val = matrix D k.val * sH w →
        R.s w * R.i h = R.i k * R.s w) →
      ∀ ξ : ZPair.Hom R,
      let coord := AnalyticDual.character (newAction K Z)
      let lam := ξ.lambdaH pair .prime
      let f := classicalPrime D' q.toMonoidHom a₀ d dG dH ℓ pair art jH s₀ sH
      ∃ P : GroupExtension (rationalPoints Z.Z.toGrp) (rationalPoints Z.H) (ReductivePoints F H),
        P.inl = rationalPoints.map Z.i ∧ P.rightHom = zProjection Z ∧
        ∃ s : W →ₜ* D.group, (∀ w, (s w).val = (sH w,w)) ∧
          let factor := fun z : ordinaryCocycles (newAction K Z) q =>
            ∀ w, ξ.ξ (s w) = R.new ((coord (z.val w))⁻¹) * R.s w
          (∃! z, factor z) ∧
          ∀ z, factor z →
            (∀ (t : TwoCocycle (oldCentreAction K Z)) (u : ParameterCochain t q) (e : W → D.group),
              (∀ w, s w = (R.old (AnalyticDual.character (oldCentreAction K Z) (u.val w))).val * e w) →
              let u₁ := twistCochain (pullParameter (zCentreMap K Z) u) z
              (∀ w, ξ.ξ (e w) = R.new ((coord (u₁.val w))⁻¹) * R.s w) ∧
              ∀ w, pull (inclusion K Z) (coord (u₁.val w)) = (ξ.parameter w)⁻¹) ∧
            let b := fun w => coord (z.val w)
            let paired := CentralPairing.ViaTorus q.toMonoidHom pair Z.isZExtension.source_reductive b
            let g := classicalZPrime D' q.toMonoidHom a₀ d dG dH ℓ pair art jH s₀ sH Z b
            (∃! ν, paired ν) ∧
            ∀ ν, paired ν →
              ν.comp P.inl = lam⁻¹ ∧ ν.comp P.inl = ξ.lambdaH pair .renormalized ∧
              ∀ {Y : Type} [Group Y] [TopologicalSpace Y]
                (C : GroupExtension (rootsOfUnity 2 ℂ) Y (ReductivePoints F H))
                (ψ : GenuineCharacter C.inl),
                let μ₁ := comparisonTwist C P ψ.val.toMonoidHom ν
                IsComparingCharacter C P (rootsOfUnity 2 ℂ).subtype lam μ₁ ∧
                ∀ ε : ℂ, IsPrimeDescent C P lam μ₁ (coverPrime C ψ f ε) (fun a δ => ε * g a δ)

end Langlands.Endoscopy.Cover
