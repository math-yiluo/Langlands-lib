import Langlands.Endoscopy.Tempered.SelfDualFrameStatement
import Langlands.Endoscopy.Tempered.RowDiscriminantMassProof
import Langlands.Endoscopy.Tempered.StabilizerFrameProof

/-! # Self-dual mass in the kernel and in an arbitrary frame -/

noncomputable section
open scoped Topology
namespace Langlands.Endoscopy.Tempered
open MeasureTheory Weighted HarmonicAnalysis HarmonicAnalysis.UnitConjugation

namespace SelfDualFrame

theorem transport {G Y B W : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MeasurableSpace G] [BorelSpace G] {μ : Measure G} [TopologicalSpace Y] [MulAction G Y]
    [TopologicalSpace B] [Zero B] [MeasurableSpace B] [BorelSpace B]
    [TopologicalSpace W] [Zero W] [MeasurableSpace W] [BorelSpace W]
    {T : OrbitTerm μ Y} {e : Y → G} {C : B → Y} {D : W → Y}
    {db : Measure B} {dw : Measure W} {a : ℂ} (l : B ≃ₜ W) (hl : l 0 = 0)
    (he : ∀ z, D (l z) = C z) (hm : db.map l = dw) (h : T.FrameMass e C db a) :
    T.FrameMass e D dw a := by
  obtain ⟨m,bo,mm,dh,ih,ir,hco,V,hV,hv⟩ := h
  refine ⟨m,bo,mm,dh,ih,ir,hco,l '' V,?_,?_⟩
  · have h0 : l.symm 0 = 0 := by rw [← hl, l.symm_apply_apply]
    rw [show l '' V = l.symm ⁻¹' V from l.image_eq_preimage_symm V]
    exact l.symm.continuous.continuousAt.preimage_mem_nhds (by rwa [h0])
  intro S hS ho hc
  have hsub : l ⁻¹' S ⊆ V := (Set.preimage_mono hS).trans (Set.preimage_image_eq _ l.injective).le
  have heq : (e ∘ C) '' (l ⁻¹' S) = (e ∘ D) '' S := by
    rw [show e ∘ C = (e ∘ D) ∘ l from funext fun z => congrArg e (he z).symm,
      Set.image_comp, Set.image_preimage_eq _ l.surjective]
  have hv' := hv _ hsub (ho.preimage l.continuous) (l.isCompact_preimage.mpr hc)
  have hmp : MeasurePreserving l db dw := ⟨l.continuous.measurable,hm⟩
  rwa [heq, hmp.measureReal_preimage ho.measurableSet.nullMeasurableSet] at hv'

end SelfDualFrame

theorem selfDualFrame : SelfDualFrameStatement := by
  intro F _ _ _ _ _ _ G _ _ _ _ _ μ Y _ _ _ _ _ _ _ R _ _ _ _ T i ρ e ψ β d
    hi he he0 hex ha hd hs hn hsk hD
  let K := LinearMap.ker d
  let γ := β.comp K.subtype K.subtype
  let dm := pairingSelfDualMeasure ψ γ
  let : IsModuleTopology F K := isModuleTopologyOfFiniteDimensional
  have hγ : γ.Nondegenerate := RowDiscriminantMass.pullback_nondegenerate hs hn hsk
    (C := K.subtype) K.subtype_injective K.range_subtype hD
  have sγ : γ.IsSymm := ⟨fun z y => hs.eq z.val y.val⟩
  constructor
  · let : IsFiniteDimensionalOverLocalField F K := ⟨inferInstance, inferInstance⟩
    let : dm.IsAddHaarMeasure := isAddHaarMeasure_selfDualMeasure
      (isSelfDualBicharacter_pairingCharacter ψ sγ hγ)
    have hk (z : Y) : Commute (i z) (i T.x) ↔ z ∈ K.subtypeL.range := by
      change Commute (i z) (i T.x) ↔ z ∈ K.subtype.range
      rw [K.range_subtype, LinearMap.mem_ker, ← hi.injective.eq_iff, hd, map_zero, sub_eq_zero]
      exact eq_comm
    obtain ⟨a,ha',hm,_⟩ := stabilizerFrame dm T i ρ e K.subtypeL hi he he0 hex ha
      K.subtype_injective hk
    exact ⟨a,ha',hm⟩
  intro B _ _ _ _ _ C a hC hk
  let : IsModuleTopology F B := isModuleTopologyOfFiniteDimensional
  let l : B ≃ₗ[F] K := (LinearEquiv.ofInjective C hC).trans (LinearEquiv.ofEq _ _ hk)
  let L := l.toContinuousLinearEquiv.toHomeomorph
  have hL (z : B) : K.subtype (L z) = C z := rfl
  have h0 : L 0 = 0 := map_zero l
  let db := pairingSelfDualMeasure ψ (β.comp C C)
  have hm : db.map L = dm := by
    have sn : (β.comp C C).IsSymm := ⟨fun z y => hs.eq (C z) (C y)⟩
    have nn := RowDiscriminantMass.pullback_nondegenerate hs hn hsk hC hk hD
    exact map_selfDualMeasure_pairing_of_modulus_eq_one ψ _ _ sn sγ nn hγ l
      (LinearEquiv.refl F B) (fun _ _ => rfl) (by simp)
  constructor
  · have hm' : dm.map L.symm = db := by
      rw [← hm, Measure.map_map L.symm.continuous.measurable L.continuous.measurable,
        show L.symm ∘ L = id from funext L.symm_apply_apply, Measure.map_id]
    apply SelfDualFrame.transport L.symm (by rw [← h0, L.symm_apply_apply]) _ hm'
    intro z
    rw [← hL, L.apply_symm_apply]
  · exact SelfDualFrame.transport L h0 hL hm

end Langlands.Endoscopy.Tempered
