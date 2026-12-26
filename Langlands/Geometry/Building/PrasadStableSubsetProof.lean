import Langlands.Geometry.Building.PrasadStableSubsetStatement
import Langlands.BruhatTits.IntegralModels.UnramifiedParahoricModelProof
import Langlands.GroupScheme.IntegralModel.UnramifiedSmoothDescentProof
import Langlands.Geometry.Building.KPUnramifiedLiftParahoricDescent

/-! # Descent of the connected fixer under setwise Galois stability -/

noncomputable section
universe u
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj ValuativeRel
open Langlands.GroupScheme Langlands.GroupScheme.GaloisPointComparison
open Langlands.LocalGalois.Separable Langlands.BruhatTits.IntegralModels

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Langlands.Geometry.Building

set_option maxHeartbeats 1200000 in
private theorem zeroFixer_eq_intersection {F : Type u} [Field F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {H : GroupScheme (Spec (CommRingCat.of (inertiaFixedField F)))} [IsAffineHom H.X.hom]
    (B : MaximalUnramified.BuildingData F H) (E : UnramifiedZeroDatum F H)
    (hZ : IsTorus B.centralizer.Z) (Ω : Set B.Apartment) (hne : Ω.Nonempty) :
    E.zeroPoints ⊓ B.pointwiseFixer (B.apartmentMap '' Ω) = ⨅ x ∈ Ω, B.moyPrasad hZ x 0 := by
  have hpoint := E.zeroPoints_inf_fixer_eq_moyPrasad_of_sharpComparison B
    unramifiedZeroFixerSharpComparison hZ
  apply le_antisymm
  · refine le_iInf fun x => le_iInf fun hx => ?_
    rw [← hpoint]
    intro g hg
    refine ⟨hg.1, B.mem_fixer.mpr ?_⟩
    exact B.apartment.mem_pointwiseFixer.mp hg.2 (B.apartmentMap x) ⟨x, hx, rfl⟩
  · have hle (x) (hx : x ∈ Ω) : (⨅ y ∈ Ω, B.moyPrasad hZ y 0) ≤
        E.zeroPoints ⊓ B.fixer (B.apartmentMap x) := by
      rw [hpoint]
      exact iInf₂_le x hx
    obtain ⟨x, hx⟩ := hne
    refine le_inf ((hle x hx).trans inf_le_left) ?_
    intro g hg
    apply B.apartment.mem_pointwiseFixer.mpr
    rintro _ ⟨y, hy, rfl⟩
    exact B.mem_fixer.mp (hle y hy hg).2

set_option maxHeartbeats 1400000 in
/-- Setwise stability preserves the full-model integral subgroup. After
simultaneous descent of both models, compare the neutral points with the
individual depth-zero groups. -/
theorem prasadStableSubset : PrasadStableSubsetStatement.{u} := by
  intro F _ _ _ _ G _ hG B A E Ω hne hb hstable
  have : IsAffineHom (baseChanged F (inertiaFixedField F) G).X.hom := by
    change IsAffineHom (CategoryTheory.Limits.pullback.snd G.X.hom (baseMap F (inertiaFixedField F)))
    infer_instance
  obtain ⟨M, hfull, hneutral⟩ := unramifiedParahoricModel F G B E 1 Ω hne hb
  simp only [one_smul] at hfull hneutral
  have : Smooth G.X.hom := hG.smooth
  have : ConnectedSpace G.X.left := hG.connectedSpace
  obtain ⟨D, ⟨e⟩⟩ := unramifiedNeutralModelDescent IntegralModel.unramifiedSmoothModelDescent
    F G G.geometricallyConnected_of_connected M (by
      intro σ g hg
      rw [hfull] at hg ⊢
      refine ⟨(rationalConjugate_mem_characterValuationKernel_iff F (inertiaFixedField F) G
        (MaximalUnramified.valuation F) σ (MaximalUnramified.valuation_galois F σ) g).mpr hg.1,
        B.apartment.mem_pointwiseFixer.mpr ?_⟩
      rintro _ ⟨x, hx, rfl⟩
      obtain ⟨y, hy, rfl⟩ := (show x ∈ A.apartment σ '' Ω by rw [hstable]; exact hx)
      have h := congrArg (A.action σ)
        (B.apartment.mem_pointwiseFixer.mp hg.2 (B.apartmentMap y) ⟨y, hy, rfl⟩)
      rw [A.action_smul, A.action_apartmentMap] at h
      exact h)
  have hZ : IsTorus B.centralizer.Z :=
    isTorus_of_quasiSplit_torusCentralizer
      quasiSplitTorusCentralizerExistence maximalSplitTorusConjugacy
      ((unramifiedQuasiSplit_of_henselianDiscrete henselianDiscreteQuasiSplit)
        F (baseChanged F (inertiaFixedField F) G) B.isConnectedReductive)
      B.isMaximalSplitTorus B.centralizer.isRepresentedBy
  refine ⟨D, M, ⟨e⟩, hfull, hneutral, e.neutral_integralPoints_eq_comap, hZ, ?_⟩
  rw [hneutral]
  exact zeroFixer_eq_intersection B E hZ Ω hne

end Langlands.Geometry.Building
