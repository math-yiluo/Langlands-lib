import Langlands.Endoscopy.Rigid.PrescribedChoiceReduction
import Langlands.Endoscopy.TransferFactor.ChoiceExistenceStatement

/-! # Conditional comparison for Weil data in the unprimed convention -/

noncomputable section

universe u

namespace Langlands.Endoscopy.Rigid

open TwistedConjugacy StableOrbit ProfiniteCohomology GaloisCohomology ClassFieldTheory.Local
open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme
open Langlands.Endoscopy.Parameter Langlands.Endoscopy.Generic Langlands.Endoscopy.Data
open Langlands.Endoscopy.LocalDuality Multiplicative
open scoped _root_.CategoryTheory.MonObj
open Langlands.Endoscopy.TransferFactor

variable {F K : Type u} [Field F] [Field K] [Algebra F K]

variable [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] [CharZero F]
  [IsSepClosure F K] [IsGalois F K]

/-- Apply the prescribed-choice reduction to Weil data with root reciprocity, assuming the
existence assertion at the initial image. Admissibility at the second point is proved. -/
theorem rigidFactorTrivial_of_weilChoiceExists
    (hex : Weil.QuasiSplitChoiceExistsStatement.{u})
    {inv : cohomology (unitsModule F K) 2 → RationalModIntegers}
    (hinv : ∀ y, inv y = GaloisCohomology.Local.invariant F K y)
    {W : UExtension F K} {iotaT : TorusFamily W} (hiota : IsKalethaTorusFamily inv W iotaT)
    (hsurj : ∀ i : Level F K, Function.Surjective (levelProj (F := F) (K := K) i))
    {WF : Type u} [Group WF] [TopologicalSpace WF] {L : MatrixLGroup WF}
    {D : StandardEndoscopicDatum L} {q : WF →* (K ≃ₐ[F] K)}
    {XG : ReductiveObject F} [IsAffineHom XG.G.X.hom] [LocallyOfFiniteType XG.G.X.hom]
    (hXG : XG.IsValid K) {dG : GaloisPinningData F K XG.G}
    {jG : PinnedDualTorus dG →* ComplexGL L.n}
    {xG : dG.rootIndex → Multiplicative ℂ →* ComplexGL L.n}
    {XH : ReductiveObject F} [IsAffineHom XH.G.X.hom] [LocallyOfFiniteType XH.G.X.hom]
    [IsAffineHom XH.Gbar.X.hom] {hXH : XH.IsValid K} {dH : GaloisPinningData F K XH.G}
    {jH : PinnedDualTorus dH →* ComplexGL L.n}
    {xH : dH.rootIndex → Multiplicative ℂ →* ComplexGL L.n}
    {ℓ : cocharacterLattice dH.toSplitPinning.torus →+ cocharacterLattice dG.toSplitPinning.torus}
    {ζ : XG.Z ≅ XH.Z} {s : ReductiveDualPlus hXH}
    (hD : IsRefinedEndoscopicDatum D q XG dG jG xG XH hXH dH jH xH ℓ ζ s)
    (a₀ : AlgebraicFundamentalGroup.Choice F XG.G) [IsAffineHom a₀.cover.X.hom]
    [LocallyOfFiniteType a₀.cover.X.hom] {dsc : GaloisPinningData F K a₀.cover}
    {pair : TorusPairingFamily F K WF} {art : Subgroup WF → WF → Kˣ}
    {s₀ sH : WF → ComplexGL L.n} {v : AbsoluteValue F ℝ}
    {Δ : affinePoints XH.G (CommAlgCat.of F F) → affinePoints XG.G (CommAlgCat.of F F) → ℂ}
    {γH' : affinePoints XH.G (CommAlgCat.of F F)} {γG' : affinePoints XG.G (CommAlgCat.of F F)}
    (hΔ : IsTransferFactorAt D q a₀ dsc dG dH ℓ pair art jH s₀ sH v Δ γH' γG')
    {c' : QuasiSplitChoice F K L.untwisted XG.G XH.G}
    (hc' : IsQuasiSplitChoice D q a₀ dsc dG dH ℓ pair art jH s₀ sH γH' γG' c')
    (hd : Weil.IsQuasiSplitTransferData D q a₀ dsc dG dH ℓ pair art jH s₀ sH)
    (hart : ∀ (T : CommGroupScheme (Spec (CommRingCat.of F))) (iT : T.toGrp ⟶ XG.G),
      IsMaximalTorus iT → Weil.IsRootArtinFamily q art iT) :
    IsRigidStableFactor iotaT hsurj XG hXG dG XH hXH dH ℓ s Δ := by
  apply rigidFactorTrivial_of_prescribedChoices hinv hiota hsurj hXG hD a₀ hΔ hc'
  obtain ⟨p, _, hp⟩ := hD.image
  intro T iT hT TH iH f δH
  exact hex F K WF L.untwisted _ D q XG.G XH.G a₀ dsc dG dH ℓ pair art jH s₀ sH hd
    ⟨pinnedCenter p (centerImage s), hp⟩ T iT hT TH iH f δH (hart T iT hT)

end Langlands.Endoscopy.Rigid
