import Langlands.Endoscopy.Rigid.WeilSpecializationStatement
import Langlands.Endoscopy.Rigid.WhittakerPrescribedChoiceReduction
import Langlands.Endoscopy.Rigid.SL2PairingInverse

/-! # The trivial rigid inner twist for the prime Whittaker normalization -/

noncomputable section

namespace Langlands.Endoscopy.Rigid

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme
open Langlands.Endoscopy.Parameter Langlands.Endoscopy.Generic Langlands.Endoscopy.Data
open Langlands.Endoscopy.TransferFactor
open scoped _root_.CategoryTheory.MonObj

universe u

/-- Inverting the refined element gives a pinned refinement of the inverse datum
with the original dual tori and sections. -/
theorem IsPinnedRigidDatum.of_inverseDatum
    {F K : Type u} [Field F] [Field K] [Algebra F K] [IsSepClosure F K]
    {WF : Type u} [Group WF] [TopologicalSpace WF] {L : MatrixLGroup WF}
    {D D' : StandardEndoscopicDatum L} {q : WF →* (K ≃ₐ[F] K)}
    {XG : ReductiveObject F} [IsAffineHom XG.G.X.hom] [LocallyOfFiniteType XG.G.X.hom]
    {dG : GaloisPinningData F K XG.G} {jG : PinnedDualTorus dG →* ComplexGL L.n}
    {xG : dG.rootIndex → Multiplicative ℂ →* ComplexGL L.n}
    {XH : ReductiveObject F} [IsAffineHom XH.G.X.hom] [LocallyOfFiniteType XH.G.X.hom]
    {hXH : XH.IsValid K} {dH : GaloisPinningData F K XH.G}
    {jH : PinnedDualTorus dH →* ComplexGL L.n}
    {xH : dH.rootIndex → Multiplicative ℂ →* ComplexGL L.n}
    {ℓ : cocharacterLattice dH.toSplitPinning.torus →+ cocharacterLattice dG.toSplitPinning.torus}
    {ζ : XG.Z ≅ XH.Z} {s : ReductiveDualPlus hXH} {s₀ sH : WF → ComplexGL L.n}
    (h : IsPinnedRigidDatum D q XG dG jG xG XH hXH dH jH xH ℓ ζ s s₀ sH)
    (hi : IsInverseDatum D D') :
    IsPinnedRigidDatum D' q XG dG jG xG XH hXH dH jH xH ℓ ζ s⁻¹ s₀ sH := by
  refine { h with refined := ?_, dualH := ?_ }
  · refine { h.refined with endoscopic := ?_, image := ?_ }
    · unfold IsEndoscopicGroup
      rw [hi.1]
      exact h.refined.endoscopic
    · obtain ⟨p, hp, he⟩ := h.refined.image
      refine ⟨p, hp, ?_⟩
      rw [hi.2, ← he]
      exact map_inv jH (pinnedCenter p (centerImage s))
  · rw [hi.1]
    exact h.dualH

/-- Kaletha (5.10) for the trivial twist, assuming prescribed choices for the Weil data. -/
theorem rigidWhittakerWeilTrivial : RigidWhittakerWeilTrivialStatement.{u} := by
  intro hex F K _ _ _ _ _ _ _ _ _ inv hinv W _ iotaT hiota hsurj WF _ _ L D q XG _ _ hXG dG jG xG
    XH _ _ _ hXH dH jH xH ℓ ζ s a₀ _ _ dsc pair art s₀ sH v hD hd hart D' ε Δ _ hΔ gH δ₀ w hw
  obtain ⟨hi, hnorm⟩ := hΔ
  have hd' : Weil.IsQuasiSplitTransferData D' q a₀ dsc dG dH ℓ pair art jH s₀ sH :=
    { hd with dualH := by rw [hi.1]; exact hd.dualH }
  have hstable := rigidFactorTrivial_of_isWhittakerNormalized hex hinv hiota hsurj hXG
    (hD.of_inverseDatum hi).refined a₀ ε hnorm hd' hart
  obtain ⟨a, b, hab, hw⟩ := hw
  exact hstable gH δ₀ w ⟨a, b⁻¹, hab.inv, by rw [inv_inv]; exact hw⟩

end Langlands.Endoscopy.Rigid
