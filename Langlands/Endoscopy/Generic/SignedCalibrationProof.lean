import Langlands.Endoscopy.Generic.SignedCalibration
import Langlands.Endoscopy.Generic.SignedIrreducibleProof
import Langlands.Endoscopy.Generic.SignedNilConvergenceProof
import Langlands.Endoscopy.Generic.SignedShiftProof
import Langlands.Endoscopy.Generic.PrincipalRealizationProof
import Langlands.BaseChange.TwistedCharacter.GeneralLinearUnimodular
import Langlands.HarmonicAnalysis.Distribution.TwistedOrbitTestsProof

/-! # Principal calibration from the twisted expansion on the fixed group -/

noncomputable section
namespace Langlands.Endoscopy.Generic
open Langlands.Endoscopy.Classification HarmonicAnalysis MeasureTheory ECR Filter Whittaker Hecke
open Tempered HarmonicAnalysis.UnitConjugation ClassicalPacket QuasiSplitUnitary MulAction
open scoped _root_.Topology Classical _root_.Matrix.Norms.Elementwise

universe u v w i r o j b h z e a p k y q

attribute [local instance] LocalFieldTopology.generalLinear_t2Space
  LocalFieldTopology.generalLinear_locallyCompactSpace
  LocalFieldTopology.generalLinear_totallyDisconnectedSpace
  LocalFieldTopology.generalLinear_secondCountableTopology

/-- Transport Haar measure from the stabilizer of a fixed vector. -/
private theorem haarOfFixedVector {H : Type} [Group H] [TopologicalSpace H]
    [IsTopologicalGroup H] [LocallyCompactSpace H] [T2Space H]
    [MeasurableSpace H] [BorelSpace H] {T : Type} [MulAction H T] (v : T)
    (hv : ∀ j : H, j • v = v)
    (h : let S := stabilizer H v
         ∀ [LocallyCompactSpace S] [MeasurableSpace S] [BorelSpace S]
           (ds : Measure S) [ds.IsHaarMeasure], ds.IsMulRightInvariant) :
    ∃ ν : Measure H, ν.IsHaarMeasure ∧ ν.IsMulRightInvariant := by
  let S := stabilizer H v
  let e : S ≃ₜ* H := {
    toFun := Subtype.val
    invFun := fun j => ⟨j,hv j⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl
    map_mul' := fun _ _ => rfl
    continuous_toFun := continuous_subtype_val
    continuous_invFun := continuous_id.subtype_mk _ }
  let _ : LocallyCompactSpace S := e.toHomeomorph.locallyCompactSpace_iff.mpr inferInstance
  let _ : MeasurableSpace S := _root_.borel _
  let _ : BorelSpace S := ⟨rfl⟩
  let ds : Measure S := Measure.haar
  have : ds.IsMulRightInvariant := h ds
  exact ⟨ds.map e,e.isHaarMeasure_map ds,QuotientIntegration.isMulRightInvariant_map e ds⟩

private theorem signedModuleTopology (F T : Type) [NontriviallyNormedField F] [CompleteSpace F]
    [NormedAddCommGroup T] [NormedSpace F T] [FiniteDimensional F T] : IsModuleTopology F T :=
  isModuleTopologyOfFiniteDimensional

private abbrev matrixBorel (T : Type) [NormedAddCommGroup T] := _root_.borel T

private theorem signedBorel (T : Type) [NormedAddCommGroup T] :
    letI : MeasurableSpace T := matrixBorel T
    BorelSpace T := by
  let _ : MeasurableSpace T := matrixBorel T
  exact ⟨rfl⟩

set_option maxHeartbeats 2400000 in
theorem signedCalibration : SignedCalibrationStatement.{u,v,w,i,r,o,j,b,h,z,e,a,p,k,y,q} := by
  intro F _ _ _ _ _ _ W _ _ K B D x X w' H occ hlabel p₀ hp E
  let _ := E.canonicalNormedField
  let _ := E.canonicalValuativeRel
  let _ : IsNonarchimedeanLocalField E.Carrier := E.canonicalTopologicalData.localField
  intro alg fd σ hσ ψ₀ n
  let _ : IsModuleTopology F E.Carrier := isModuleTopologyOfFiniteDimensional
  intro ψ G
  let _ : MeasurableSpace G := _root_.borel G
  let _ : BorelSpace G := ⟨rfl⟩
  intro θ μ _ _ α Vρ _ _ ρ ha aρ ℓ hmap htwist hirr hℓ hfix Hθ ι T i
  let _ := signedModuleTopology F T
  let _ : MeasurableSpace Hθ := _root_.borel _
  let _ : BorelSpace Hθ := ⟨rfl⟩
  let _ : MeasurableSpace T := matrixBorel T
  let _ : BorelSpace T := signedBorel T
  let _ := signedBorel T
  intro X₁ X₂ m δ τ d dT
  let _ : CharZero E.Carrier := Algebra.charZero_of_charZero F E.Carrier
  let _ : CompleteSpace E.Carrier := FiniteDimensional.complete F E.Carrier
  let _ : IsUltrametricDist E.Carrier := IsUltrametricDist.of_normedAlgebra F
  let _ : IsUltrametricDist (Matrix (Fin (n+1)) (Fin (n+1)) E.Carrier) :=
    UltrametricMatrix.isUltrametricDist
  let _ : ProperSpace T := FiniteDimensional.proper F T
  let _ : NonarchimedeanGroup G := LocalFieldTopology.generalLinear_nonarchimedean _ _
  let _ : NonarchimedeanGroup Hθ :=
    Distribution.TwistedOrbitTestsProof.nonarchimedeanGroup_subgroup Hθ
  have hclosed : IsClosed (Hθ : Set G) := by
    have hθ := continuous_glTwist σ (n+1) hσ σ.toLinearEquiv.toLinearMap.continuous_of_finiteDimensional
    convert isClosed_eq hθ continuous_id using 1
    exact Set.ext (fun g => mem_groupOf_iff_fixed σ hσ g)
  let _ : LocallyCompactSpace Hθ := hclosed.locallyCompactSpace
  have he : Topology.IsEmbedding ι := Topology.IsEmbedding.subtypeVal
  let _ : SecondCountableTopology Hθ := he.secondCountableTopology
  have hgroup : ∀ g, θ g = g ↔ ∃ j, ι j = g := by
    intro g
    rw [← mem_groupOf_iff_fixed σ hσ g]
    exact ⟨fun hg => ⟨⟨g,hg⟩,rfl⟩,by rintro ⟨j,rfl⟩; exact j.property⟩
  have hi : Topology.IsEmbedding i := Topology.IsEmbedding.subtypeVal
  have hT : ∀ v, v ∈ T ↔ signedAdjoint σ (n+1) v = -v := by
    intro v
    change signedAdjoint σ (n+1) v + v = 0 ↔ _
    exact eq_neg_iff_add_eq_zero.symm
  have hr : ∀ v, v ∈ Set.range i ↔ signedAdjoint σ (n+1) v = -v := by
    intro v
    rw [← hT]
    exact ⟨by rintro ⟨j,rfl⟩; exact j.property,fun hv => ⟨⟨v,hv⟩,rfl⟩⟩
  let _ : MulAction Hθ T := SignedGrading.conjugation σ (n+1) T hσ hT
  have hact : ∀ j v, i (j • v) = (ι j).val * i v * ((ι j)⁻¹).val := fun _ _ => rfl
  let z : T := ⟨oppositeUnitShift (n+1) E.Carrier,(hT _).mpr (signedShift σ n).1⟩
  obtain ⟨hcont,hmod⟩ := signedOrbitModulus σ hσ (n+1) ι i he hgroup hi hr hact
  obtain ⟨ν,hν,hν'⟩ := haarOfFixedVector (H := Hθ) (0 : T)
    (fun j => hi.injective (by rw [hact]; simp)) (hmod 0).2.1
  have : μ.IsMulRightInvariant := BaseChange.generalLinear_isMulRightInvariant E.Carrier (n+1) μ
  have hq := signedNilConvergence σ hσ (n+1) ι i he hgroup hi hr hact ν
  let dT' : @AdditiveHaarMeasure T _ _ (matrixBorel T) := dT
  obtain ⟨-,-,-,-,V,eθ,β,hs,hn,t₀,c,P,u,hV,hV1,hconj,hf,hf1,hfv,hfe,hβ,ht,
    -,hhaar,hright,hpush,hfib,hu,expand⟩ :=
    signedIrreducible.{0,y} σ hσ n ψ₀ i z ι he hgroup hi hr hact rfl μ ν dT' hq
  obtain ⟨L,hL,-,-⟩ := principalRealization.{u,v,w,i,0,r,o,a,0,h,y} B D x μ θ α
    (glTwist_involutive σ (n+1) hσ) hmap htwist ρ ha hirr aρ _ _ ℓ hℓ hfix
  obtain ⟨O,fo,A,r₀,hdata,hreg,hlow,hli,hg,C,happ,hst,hinv,hd,hiso⟩ := expand ρ ha L hirr
  refine ⟨inferInstance,z,c • ν,V,eθ,β,hs,hn,t₀,P,u,O,fo,A,r₀,hact,hcont,rfl,hhaar,hright,
    hV,hV1,hconj,hf,hf1,hfv,hfe,hβ,ht,hd,hpush,hfib,hu,hdata,hreg,hlow,hli,?_⟩
  intro J _ M _ b' f U c' Δ R M₀ hfibre horb hscaled houter hadj htr j₀ hlattice
  refine PrincipalCalibration.gl H occ hlabel p₀ E σ hσ ψ n μ α ρ ha aρ ℓ C ψ₀ hs hn dT' A
    (tensorLift eθ P u) t₀ r₀ d M f U c' Δ j₀ hmap htwist hirr hℓ hfix ht hreg hlow ?_
    happ hst hinv hd hiso hli hfibre horb hscaled houter ⟨hadj,htr⟩ hlattice
  intro L' hL'
  have heq : L'.op.toLinearMap = L.op.toLinearMap :=
    LinearMap.ext fun v => aρ.injective ((hL' v).trans (hL v).symm)
  rw [heq]
  exact hg u hu

end Langlands.Endoscopy.Generic
