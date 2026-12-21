import Langlands.Representation.Archimedean.CoverInducedCompactFrechet
import Langlands.Representation.RealReductive.CyclicVectorFlowLimit
import Langlands.Analysis.FrechetClosedGraphLift

/-! # The smooth topology of normalized induction -/

set_option autoImplicit false
noncomputable section

namespace Langlands.RealReductive.ParabolicPair

open Langlands.Archimedean Function _root_.Topology
open scoped _root_.Topology

universe u v b

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G} (P : ParabolicPair R)
  (σ : HilbertRepresentation.{v,b} P.zeroLeviSubgroup) (ν : P.ComplexDual)

local notation "S" => P.normalizedInductionSmooth σ ν
local notation "p₀" => MonoidHom.id G
local notation "hp₀" => isFiniteCentralCover_id G
local notation "K" => R.maximalCompact
local notation "γ" => R.coverOneParameter p₀

local instance : CompactSpace ↥(R.coverMaximalCompact p₀) := inferInstanceAs (CompactSpace ↥K)

/-- Uniform convergence on `K` of all ambient right derivative words. -/
abbrev smoothInductionTopology : TopologicalSpace S :=
  coverInducedSectionTopology p₀ P (P.idCoverRep σ) ν

/-- Additive uniformity of the smooth topology. -/
abbrev smoothInductionUniformSpace : UniformSpace S :=
  coverInducedSectionUniformSpace p₀ P hp₀ (P.idCoverRep σ) ν

/-- The compact coordinate for an ambient word, including words in Levi directions. -/
abbrev smoothInductionWord (w : List ↥R.lieAlgebra) : S →ₗ[ℂ] C(K, σ.Space) :=
  coverInducedSectionRightWord p₀ P (P.idCoverRep σ) ν w

theorem continuous_smoothInduction_iff {X : Type*} [TopologicalSpace X] {f : X → S} :
    Continuous[inferInstance, P.smoothInductionTopology σ ν] f ↔
      ∀ w, Continuous (fun x => P.smoothInductionWord σ ν w (f x)) :=
  continuous_coverInducedSectionTopology_iff p₀ P (P.idCoverRep σ)

theorem continuous_smoothInductionWord (w : List ↥R.lieAlgebra) :
    Continuous[P.smoothInductionTopology σ ν, inferInstance] (P.smoothInductionWord σ ν w) :=
  continuous_coverInducedSectionRightWord p₀ P (P.idCoverRep σ) ν w

theorem continuous_normalizedInductionCompactRestriction :
    Continuous[P.smoothInductionTopology σ ν, inferInstance]
      (P.normalizedInductionCompactRestriction σ ν) :=
  P.continuous_smoothInductionWord σ ν []

theorem injective_normalizedInductionCompactRestriction :
    Injective (P.normalizedInductionCompactRestriction σ ν) := by
  intro F F' h
  apply P.inducedCompactRestriction_injective p₀ hp₀ (P.idCoverRep σ) ν
  exact congrArg (fun a : C(K, σ.Space) => (a : K → σ.Space)) h

/-- A left translate of a smooth section, restricted to `K`. -/
def smoothInductionTranslatedRestriction (F : S) (g : G) : C(K, σ.Space) :=
  ⟨fun k => F.val (g * k),
    (continuous_of_mem_normalizedInductionSmooth F.property).comp
      (continuous_const.mul continuous_subtype_val)⟩

/-- Differentiation in the translate variable holds in the supremum norm. -/
theorem isSmoothAlong_smoothInductionTranslatedRestriction (F : S) :
    IsSmoothAlong γ (P.smoothInductionTranslatedRestriction σ ν F) := by
  obtain ⟨D, h₀, hc, hd⟩ := F.property.1
  have hj : Continuous (fun k : K => (k : G)) := continuous_subtype_val
  let W := fun w => coverTranslatedRightWord R p₀ hp₀ D hc hd hj w []
  refine ⟨fun w => W w, ?_, fun w => (W w).continuous,
    fun X w g => hasDerivAt_coverTranslatedRightWord R p₀ hp₀ D hc hd hj X w [] g⟩
  funext g
  ext k
  exact congrFun h₀ (g * k)

theorem norm_idCoverRep (hσ : σ.IsUnitary) (m : P.coverM p₀) (x : σ.Space) :
    ‖P.idCoverRep σ m x‖ = ‖x‖ := hσ.norm_action _ _

theorem isUniformAddGroup_smoothInduction :
    let : UniformSpace ↥S := P.smoothInductionUniformSpace σ ν
    IsUniformAddGroup S :=
  isUniformAddGroup_coverInducedSection p₀ P hp₀ (P.idCoverRep σ) ν

theorem completeSpace_smoothInduction (hσ : σ.IsUnitary) :
    let : UniformSpace ↥S := P.smoothInductionUniformSpace σ ν
    CompleteSpace S :=
  completeSpace_coverInducedSection p₀ P hp₀ (P.idCoverRep σ) ν (P.norm_idCoverRep σ hσ)

theorem firstCountableTopology_smoothInduction :
    let : TopologicalSpace ↥S := P.smoothInductionTopology σ ν
    FirstCountableTopology S :=
  firstCountableTopology_coverInducedSection p₀ P hp₀ (P.idCoverRep σ) ν

theorem t2Space_smoothInduction :
    let : TopologicalSpace ↥S := P.smoothInductionTopology σ ν
    T2Space S := by
  intro
  exact T2Space.of_injective_continuous (P.injective_normalizedInductionCompactRestriction σ ν)
    (P.continuous_normalizedInductionCompactRestriction σ ν)

theorem continuousSMul_smoothInduction :
    let : TopologicalSpace ↥S := P.smoothInductionTopology σ ν
    ContinuousSMul ℂ S := by
  intro
  constructor
  apply (P.continuous_smoothInduction_iff σ ν).mpr
  intro w
  simp only [map_smul]
  exact continuous_fst.smul ((P.continuous_smoothInductionWord σ ν w).comp continuous_snd)

theorem locallyConvexSpace_smoothInduction :
    let : TopologicalSpace ↥S := P.smoothInductionTopology σ ν
    LocallyConvexSpace ℝ S := by
  intro
  exact IsInducing.locallyConvexSpace
    (f := (coverInducedSectionWordMap p₀ P (P.idCoverRep σ) ν).restrictScalars ℝ)
    (isInducing_coverInducedSectionWordMap p₀ P (P.idCoverRep σ) ν)

attribute [local instance] RealReductiveGroup.maximalCompactMeasurableSpace
  RealReductiveGroup.maximalCompactBorelSpace

theorem continuous_normalizedInductionEmbed :
    Continuous[P.smoothInductionTopology σ ν, inferInstance]
      (P.normalizedInductionEmbed σ ν) := by
  let : TopologicalSpace ↥S := P.smoothInductionTopology σ ν
  exact ((ContinuousMap.toLp (E := σ.Space) 2 R.maximalCompactHaar ℂ).continuous.comp
    (P.continuous_normalizedInductionCompactRestriction σ ν)).subtype_mk
      fun F => (P.normalizedInductionEmbed σ ν F).property

/-- Testing on the whole group is equivalent to the compact criterion. -/
theorem continuous_smoothInduction_iff_joint (hσ : σ.IsUnitary)
    {X : Type*} [TopologicalSpace X] {f : X → S} :
    Continuous[inferInstance, P.smoothInductionTopology σ ν] f ↔
      ∀ w, Continuous (fun z : X × G => iteratedRightDerivative γ w (f z.1).val z.2) := by
  let : TopologicalSpace ↥S := P.smoothInductionTopology σ ν
  let : LocallyCompactSpace G := R.locallyCompactSpace
  let : T2Space G := R.t2Space
  constructor
  · intro hf w
    refine continuous_iff_continuousAt.mpr fun z => ?_
    obtain ⟨B, hc, hB⟩ := exists_compact_mem_nhds z.2
    let : CompactSpace B := isCompact_iff_compactSpace.mp hc
    have h : Continuous (fun F : S => coverInducedSectionRightWordAlong p₀ P (P.idCoverRep σ)
        (j := ((↑) : B → G)) continuous_subtype_val ν w F) :=
      continuous_coverInducedSectionRightWord_on_isCompact p₀ P hp₀
        (P.idCoverRep σ) ν (P.norm_idCoverRep σ hσ) hc w
    let U : Set (X × G) := Prod.snd ⁻¹' B
    have hU : U ∈ 𝓝 z := continuous_snd.continuousAt hB
    refine (continuousOn_iff_continuous_domRestrict.mpr ?_).continuousAt hU
    have h₂ : Continuous (fun u : U => (⟨u.val.2, u.property⟩ : B)) :=
      (continuous_snd.comp continuous_subtype_val).subtype_mk _
    exact (h.comp (hf.comp (continuous_fst.comp continuous_subtype_val))).eval h₂
  · intro h
    apply (P.continuous_smoothInduction_iff σ ν).mpr
    intro w
    apply ContinuousMap.continuous_of_continuous_uncurry
    exact (h w).comp (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))

end Langlands.RealReductive.ParabolicPair
