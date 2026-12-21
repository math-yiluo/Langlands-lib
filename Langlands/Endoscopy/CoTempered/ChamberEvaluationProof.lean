import Langlands.Endoscopy.CoTempered.ChamberEvaluation
import Langlands.Endoscopy.CoTempered.RadicalCoordinatesProof
import Langlands.Endoscopy.CoTempered.CompactIntegralProof

/-! # Constructing the convergent models from their identity tests -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered.MainDiagram
open MeasureTheory GenericIntertwining Filter _root_.Topology

universe u g r m n

section
variable {G : Type g} [Group G] [TopologicalSpace G] [LocallyCompactSpace G]
  [NonarchimedeanGroup G] {P L N : Subgroup G} {O : OuterParabolic P L N}
  {R : Reflection O} [MeasurableSpace N] {μN : Measure N}
  {F : Fiber.{g,r} G} {B : F.Bottom} {a b : ℂ}

set_option maxHeartbeats 1300000 in
private def inclusions (C : ChamberAtOne.{g,r,m,n} R μN B a b) : R.Inclusions C.π C.σ := by
  let left := C.source₀.toIntertwiningMap.comp (F.left.includeImage.comp C.source.symm.toIntertwiningMap)
  let right := C.target₀.toIntertwiningMap.comp (F.right.includeImage.comp C.target.symm.toIntertwiningMap)
  refine ⟨C.j, C.injective, left, right, ?_, ?_⟩
  · have h (f) : (left f).1.1 1 = (C.j (f.1.1 1)).1.1 1 := by
      have he := C.left (C.source.symm f)
      rw [Representation.Equiv.apply_symm_apply] at he
      exact he
    intro f x
    have he := h (((Reflection.outer O).ind C.π.representation) x f)
    rw [Representation.IntertwiningMap.isIntertwining] at he
    change (left f).1.1 (1 * x) = (C.j (f.1.1 (1 * x))).1.1 1 at he
    rwa [one_mul] at he
  · have h (f) : (right f).1.1 1 = (C.j (f.1.1 1)).1.1 1 := by
      have he := C.right (C.target.symm f)
      rw [Representation.Equiv.apply_symm_apply] at he
      exact he
    intro f x
    have he := h (((Reflection.outer O).ind (R.onOuter.act C.π.representation)) x f)
    rw [Representation.IntertwiningMap.isIntertwining] at he
    change (right f).1.1 (1 * x) = (C.j (f.1.1 (1 * x))).1.1 1 at he
    rwa [one_mul] at he

set_option maxHeartbeats 1800000 in
private theorem models [BorelSpace N] [MeasurableSpace R.maximalDomain] [BorelSpace R.maximalDomain]
    [MeasurableSpace R.refinedDomain] [BorelSpace R.refinedDomain]
    (ha : a ≠ 0) (hb : b ≠ 0) (C : ChamberAtOne.{g,r,m,n} R μN B a b) :
    Nonempty (ChamberModels.{g,r,m,n} R (R.maximalMeasure μN) (R.refinedMeasure μN) B a b) := by
  obtain ⟨_, _, _, _, hmax, href⟩ := radicalCoordinates.{g,m,n} R μN
  refine ⟨⟨C.π, C.σ, inclusions C, C.source, C.target, C.source₀, C.target₀, ?_, ?_, ?_, ?_⟩⟩
  · intro f
    change _ = C.source₀ (F.left.includeImage (C.source.symm (C.source f)))
    rw [Representation.Equiv.symm_apply_apply]
  · intro f
    change _ = C.target₀ (F.right.includeImage (C.target.symm (C.target f)))
    rw [Representation.Equiv.symm_apply_apply]
  · let J := a⁻¹ • C.target.toIntertwiningMap.comp (F.maximal.comp C.source.symm.toIntertwiningMap)
    refine ⟨J, (hmax C.π J).mpr ?_, ?_⟩
    · intro f
      have he := C.maximal (C.source.symm f)
      rw [Representation.Equiv.apply_symm_apply] at he
      exact he
    · intro f
      change _ = a • a⁻¹ • C.target (F.maximal (C.source.symm (C.source f)))
      rw [Representation.Equiv.symm_apply_apply, smul_inv_smul₀ ha]
  · let J := b⁻¹ • C.target₀.toIntertwiningMap.comp (B.comp C.source₀.symm.toIntertwiningMap)
    refine ⟨J, (href C.σ J).mpr ?_, ?_⟩
    · intro f
      have he := C.refined (C.source₀.symm f)
      rw [Representation.Equiv.apply_symm_apply] at he
      exact he
    · intro f
      change _ = b • b⁻¹ • C.target₀ (B (C.source₀.symm (C.source₀ f)))
      rw [Representation.Equiv.symm_apply_apply, smul_inv_smul₀ hb]
end

private theorem smaller_region {U : Set ℂ} (hu : U.Nonempty) {p : ℂ → Prop}
    (h : ∀ z ∈ U, ∀ᶠ s in 𝓝[≠] z, p s) :
    ∃ V : Set ℂ, IsOpen V ∧ V.Nonempty ∧ ∀ s ∈ V, p s := by
  obtain ⟨z, hz⟩ := hu
  obtain ⟨W, hW, hw, hzw⟩ := mem_nhds_iff.mp (eventually_nhdsWithin_iff.mp (h z hz))
  refine ⟨W ∩ {z}ᶜ, hw.inter isClosed_singleton.isOpen_compl, ?_, fun s hs => hW hs.1 hs.2⟩
  exact Filter.nonempty_of_mem (show W ∩ {z}ᶜ ∈ 𝓝[≠] z from
    inter_mem (mem_nhdsWithin_of_mem_nhds (hw.mem_nhds hzw)) self_mem_nhdsWithin)

set_option maxHeartbeats 1400000 in
theorem chamberEvaluation : ChamberEvaluationStatement.{u,g,r,m,n} := by
  intro G _ _ _ _ P L N O R _ _ _ _ _ _ μN
  refine ⟨fun {_} _ _ _ ha hb C => models ha hb C, ?_⟩
  intro _ K D B X μ d T I a b hM hclosed hm hr U ho hu htest
  let w : Lift D.left.P₀.D D.left.P₀.D := ⟨R.w, fun x => by rw [hM]; exact R.refined x⟩
  refine ⟨D.left.P₀.modelLift w, rfl, ?_⟩
  have hsing := ((chamberNormalization X μ T (I R.w)).2.2 D.charts B).2
  obtain ⟨V, hopen, hne, hc⟩ := smaller_region hu
    (p := fun s => s ∈ U ∧ a s ≠ 0 ∧ b s ≠ 0) (by
      intro z hz
      filter_upwards [mem_nhdsWithin_of_mem_nhds (ho.mem_nhds hz), hsing z] with s hs h
      exact ⟨hs, h.1, h.2.1⟩)
  obtain ⟨hsame, hp, hp₀, _⟩ := radicalCoordinates.{g,m,n} R μN
  refine (compactIntegral.{u,g,r,m,n} D B X μ T (I R.w) hm hr R hclosed μN
    (R.maximalMeasure μN) (R.refinedMeasure μN) R.liftRadical hsame hp hp₀ V hopen hne ?_).2
  intro s hs
  obtain ⟨hsU, ha, hb⟩ := hc s hs
  exact models ha hb (htest s hsU ha hb).some

end Langlands.Endoscopy.CoTempered.MainDiagram
