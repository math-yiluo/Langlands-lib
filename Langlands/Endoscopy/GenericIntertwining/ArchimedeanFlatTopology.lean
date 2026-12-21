import Langlands.Endoscopy.GenericIntertwining.ArchimedeanFlat
import Langlands.Representation.RealReductive.SmoothInductionFrechet

/-! # Continuous maps on smooth induction and flat compact realization -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 700000

open Langlands.RealReductive Langlands.Archimedean Function TopologicalSpace

open scoped _root_.Topology

universe u v b c

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G} {P Q : ParabolicPair R}
  (σ : HilbertRepresentation.{v,b} P.zeroLeviSubgroup) (ν : P.ComplexDual)

namespace Langlands.RealReductive.ParabolicPair

local instance : CompactSpace ↥(R.coverMaximalCompact (MonoidHom.id G)) :=
  inferInstanceAs (CompactSpace ↥R.maximalCompact)

theorem completelyMetrizable_smoothInduction (hσ : σ.IsUnitary) :
    let : TopologicalSpace ↥(P.normalizedInductionSmooth σ ν) := P.smoothInductionTopology σ ν
    IsCompletelyMetrizableSpace ↥(P.normalizedInductionSmooth σ ν) := by
  intro
  let p := MonoidHom.id G
  let hp := isFiniteCentralCover_id G
  let : UniformSpace ↥(P.inducedSmooth p (P.idCoverRep σ) ν) :=
    coverInducedSectionUniformSpace p P hp (P.idCoverRep σ) ν
  let : TopologicalSpace ↥(P.inducedSmooth p (P.idCoverRep σ) ν) := P.smoothInductionTopology σ ν
  let : CompleteSpace ↥(P.inducedSmooth p (P.idCoverRep σ) ν) :=
    P.completeSpace_smoothInduction σ ν hσ
  exact (isUniformEmbedding_coverInducedSectionBasisWordMap p P hp (P.idCoverRep σ) ν)
    |>.isClosedEmbedding |>.IsCompletelyMetrizableSpace

attribute [local instance] FrechetRepresentation.isScalarTower_real

omit [IsTopologicalGroup G] in
private theorem continuous_of_comp_frechet {π : FrechetRepresentation.{v,b} G}
    {ρ : FrechetRepresentation.{v,c} G} {B : Type*} [AddCommGroup B] [Module ℂ B]
    [TopologicalSpace B] [T2Space B] [BaireSpace π.Space] (T : π.Space →ₗ[ℂ] ρ.Space)
    (j : ρ.Space →ₗ[ℂ] B) (hj : Continuous j) (hi : Injective j)
    (hT : Continuous (fun x => j (T x))) : Continuous T := by
  have hr (τ : FrechetRepresentation G) : ContinuousSMul ℝ τ.Space := by
    constructor
    exact (Complex.continuous_ofReal.comp continuous_fst).smul continuous_snd
  let : ContinuousSMul ℝ π.Space := hr π
  let : ContinuousSMul ℝ ρ.Space := by
    constructor
    exact (Complex.continuous_ofReal.comp continuous_fst).smul continuous_snd
  let i : ρ.Space →L[ℂ] B := ⟨j, hj⟩
  let L : π.Space →L[ℂ] B := ⟨j.comp T, hT⟩
  obtain ⟨A, hA⟩ := Analysis.frechetClosedGraphLift L i hi (fun x => ⟨T x, rfl⟩)
  exact A.continuous.congr fun x => hi (hA x)

variable (τ : HilbertRepresentation.{v,c} Q.zeroLeviSubgroup) (μ : Q.ComplexDual)

/-- A linear map into smooth sections is continuous if its compact values are
continuous. The source is another smooth induction with unitary coefficients. -/
theorem continuous_smoothInduction_of_compact (hσ : σ.IsUnitary) (hτ : τ.IsUnitary)
    (T : P.normalizedInductionSmooth σ ν →ₗ[ℂ] Q.normalizedInductionSmooth τ μ)
    (hT : ∀ k : R.maximalCompact, Continuous[P.smoothInductionTopology σ ν, inferInstance]
      (fun F => (T F).val k)) :
    Continuous[P.smoothInductionTopology σ ν, Q.smoothInductionTopology τ μ] T := by
  let π := P.smoothInductionFrechet σ ν hσ
  let ρ := Q.smoothInductionFrechet τ μ hτ
  let : IsCompletelyMetrizableSpace π.Space := completelyMetrizable_smoothInduction σ ν hσ
  let j : ρ.Space →ₗ[ℂ] (R.maximalCompact → τ.Space) :=
    inducedCompactRestriction (MonoidHom.id G) Q (Q.idCoverRep τ) μ
  apply continuous_of_comp_frechet (π := π) (ρ := ρ) T j
  · have hc : Continuous (fun F : ρ.Space => Q.normalizedInductionCompactRestriction τ μ F) :=
      Q.continuous_normalizedInductionCompactRestriction τ μ
    exact continuous_pi fun k => hc.eval continuous_const
  · exact Q.inducedCompactRestriction_injective (MonoidHom.id G) (isFiniteCentralCover_id G)
      (Q.idCoverRep τ) μ
  · exact continuous_pi hT

end Langlands.RealReductive.ParabolicPair

namespace Langlands.Endoscopy.GenericIntertwining.SmoothModel

variable (ν' : P.ComplexDual) (hσ : σ.IsUnitary)

include hσ in
theorem continuous_flatTransport :
    Continuous[P.smoothInductionTopology σ ν, P.smoothInductionTopology σ ν']
      (flatTransport σ ν ν') := by
  let : TopologicalSpace ↥(P.normalizedInductionSmooth σ ν) := P.smoothInductionTopology σ ν
  apply ParabolicPair.continuous_smoothInduction_of_compact σ ν σ ν' hσ hσ (flatTransport σ ν ν').toLinearMap
  intro k
  exact ((P.continuous_normalizedInductionCompactRestriction σ ν).eval
    (continuous_const (y := k))).congr fun F => (flatTransport_compact σ ν ν' F k).symm

/-- Change the exponent by a topological linear equivalence. -/
def flatTransportEquiv :
    let : TopologicalSpace ↥(P.normalizedInductionSmooth σ ν) := P.smoothInductionTopology σ ν
    let : TopologicalSpace ↥(P.normalizedInductionSmooth σ ν') := P.smoothInductionTopology σ ν'
    P.normalizedInductionSmooth σ ν ≃L[ℂ] P.normalizedInductionSmooth σ ν' := by
  intro _ _
  exact ⟨flatTransport σ ν ν', continuous_flatTransport σ ν ν' hσ,
    continuous_flatTransport σ ν' ν hσ⟩

/-- The fixed space of compact restrictions of smooth sections. -/
abbrev SmoothCompact := InducedFamilyCompactPicture (MonoidHom.id G) P (P.idCoverRep σ)

/-- Restriction to `K` at any parameter, with continuous inverse. -/
def smoothCompactEquiv :
    let : TopologicalSpace ↥(P.normalizedInductionSmooth σ ν) := P.smoothInductionTopology σ ν
    P.normalizedInductionSmooth σ ν ≃L[ℂ] SmoothCompact σ := by
  intro
  let : TopologicalSpace ↥(P.normalizedInductionSmooth σ 0) := P.smoothInductionTopology σ 0
  let e : P.normalizedInductionSmooth σ 0 ≃ₗ[ℂ] SmoothCompact σ :=
    coverInducedCompactRestrictionEquiv (MonoidHom.id G) P (isFiniteCentralCover_id G)
      (P.idCoverRep σ)
  let h : P.normalizedInductionSmooth σ 0 ≃ₜ SmoothCompact σ :=
    coverInducedCompactRestrictionHomeomorph (MonoidHom.id G) P (isFiniteCentralCover_id G)
      (P.idCoverRep σ)
  exact (flatTransportEquiv σ ν 0 hσ).trans ⟨e, h.continuous, h.symm.continuous⟩

@[simp] theorem smoothCompactEquiv_apply (F : P.normalizedInductionSmooth σ ν)
    (k : R.maximalCompact) : smoothCompactEquiv σ ν hσ F k = F.val k :=
  flatTransport_compact σ ν 0 F k

@[simp] theorem smoothCompactEquiv_symm_apply (f : SmoothCompact σ) (k : R.maximalCompact) :
    let : TopologicalSpace ↥(P.normalizedInductionSmooth σ ν) := P.smoothInductionTopology σ ν
    ((smoothCompactEquiv σ ν hσ).symm f).val k = f k := by
  intro
  exact (smoothCompactEquiv_apply σ ν hσ _ k).symm.trans
    (congrArg (fun u : SmoothCompact σ => u k) ((smoothCompactEquiv σ ν hσ).apply_symm_apply f))

end Langlands.Endoscopy.GenericIntertwining.SmoothModel
