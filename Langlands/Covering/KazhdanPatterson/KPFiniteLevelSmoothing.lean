import Langlands.Covering.KazhdanPatterson.KPLinearSphericalTest
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000

namespace Langlands.KazhdanPatterson

open _root_.MeasureTheory Langlands.HarmonicAnalysis Langlands.TraceFormula.RestrictedTensor
open Langlands.Analysis.OperatorIdeals
variable {A : Type} [Group A] {S : Type}
  {G : S → Type} [∀ p, Group (G p)]
  {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  (π : A →* (E →L[ℂ] E)) (j : ∀ p, G p →* A) (X : Submodule ℂ E)

/-- The subspace of `X` fixed simultaneously by the indicated sets of translations. -/
def kpJointFixedSpace (U : ∀ p, Set (G p)) : Submodule ℂ E where
  carrier := {x | x ∈ X ∧ ∀ p, ∀ g ∈ U p, π (j p g) x = x}
  zero_mem' := ⟨X.zero_mem, fun _ _ _ => map_zero _⟩
  add_mem' hx hy := ⟨X.add_mem hx.1 hy.1, fun p g hg =>
    (map_add _ _ _).trans (congrArg₂ (· + ·) (hx.2 p g hg) (hy.2 p g hg))⟩
  smul_mem' c _ hx := ⟨X.smul_mem c hx.1, fun p g hg =>
    (map_smul _ _ _).trans (congrArg (c • ·) (hx.2 p g hg))⟩

theorem kpJointFixedSpace_closed (U : ∀ p, Set (G p)) (hX : IsClosed (X : Set E)) :
    IsClosed (kpJointFixedSpace π j X U : Set E) := by
  change IsClosed ((X : Set E) ∩ {x | ∀ p, ∀ g ∈ U p, π (j p g) x = x})
  simp only [Set.ofPred_forall]
  exact hX.inter (isClosed_iInter fun p => isClosed_iInter fun g => isClosed_iInter fun _ =>
    isClosed_eq (π (j p g)).continuous continuous_id)

variable [CompleteSpace X]
section
variable [CompleteSpace E]

/-- Orthogonal projection to the joint fixed vectors inside `X`. -/
def kpJointFixedProjection (U : ∀ p, Set (G p)) : E →L[ℂ] E :=
  have : CompleteSpace (kpJointFixedSpace π j X U) :=
    (kpJointFixedSpace_closed π j X U (completeSpace_coe_iff_isComplete.mp (inferInstance : CompleteSpace X)).isClosed).completeSpace_coe
  (kpJointFixedSpace π j X U).starProjection

theorem kpJointFixedProjection_eq_self (U : ∀ p, Set (G p)) {x : E}
    (hx : x ∈ kpJointFixedSpace π j X U) : kpJointFixedProjection π j X U x = x := by
  have : CompleteSpace (kpJointFixedSpace π j X U) :=
    (kpJointFixedSpace_closed π j X U
      (completeSpace_coe_iff_isComplete.mp (inferInstance : CompleteSpace X)).isClosed).completeSpace_coe
  unfold kpJointFixedProjection
  exact Submodule.starProjection_eq_self_iff.mpr hx

end

variable (hn : ∀ a x, ‖π a x‖ = ‖x‖) (hX : ∀ p g, ∀ x ∈ X, π (j p g) x ∈ X)
  (B : E →L[ℂ] E) (hB : ∀ p g, Commute B (π (j p g)))

include hn hX in
theorem kpFixedSubspace_comm (p : S) (g : G p) : Commute X.starProjection (π (j p g)) := by
  let τ := π.comp (j p)
  have ht : ∀ a x, ‖τ a x‖ = ‖x‖ := fun a => hn _
  exact (comp_starProjection_of_adjoint X (τ g) (τ g⁻¹) (inner_act_left ht g)
    (hX p g) (hX p g⁻¹)).symm

include hn hX hB in
theorem kpFixedCompression_comm (p : S) (g : G p) :
    Commute (X.starProjection * B * X.starProjection) (π (j p g)) := by
  have h := kpFixedSubspace_comm π j X hn hX p g
  exact (h.mul_left (hB p g)).mul_left h

variable [CompleteSpace E] [Fintype S] [DecidableEq S] [∀ p, TopologicalSpace (G p)]
  [∀ p, IsTopologicalGroup (G p)] [∀ p, MeasurableSpace (G p)] [∀ p, BorelSpace (G p)]
  [∀ p, SecondCountableTopology (G p)] (μ : ∀ p, Measure (G p)) [∀ p, (μ p).IsHaarMeasure]
  (hc : ∀ p x, Continuous fun g => π (j p g) x)
  [∀ p, T2Space (G p)] [∀ p, LocallyCompactSpace (G p)] [∀ p, TotallyDisconnectedSpace (G p)]

include hX hB in
/-- Fixed-level trace class suffices for arbitrary finite test products after compression. -/
theorem kpFiniteTestProduct_fixed_traceClass
    (hcomm : ∀ p q, p ≠ q → ∀ g h, Commute (j p g) (j q h))
    (ht : ∀ U : ∀ p, OpenSubgroup (G p),
      IsTraceClass (X.starProjection * B * kpJointFixedProjection π j X (fun p => U p)))
    (f : ∀ p, SchwartzBruhat (G p)) :
    let Y := kpFiniteTestProduct μ π j hn hc f * (X.starProjection * B * X.starProjection)
    IsTraceClass Y ∧ ∀ x, Y x ∈ X := by
  let T := kpFiniteTestProduct μ π j hn hc f
  let P := X.starProjection
  have hp : Commute P T := kpFiniteTestProduct_comm μ π j hn hc f P
    (fun p g => (kpFixedSubspace_comm π j X hn hX p g).eq)
  have hb : Commute B T := kpFiniteTestProduct_comm μ π j hn hc f B (fun p g => (hB p g).eq)
  obtain ⟨U, hU⟩ := exists_kpFiniteTestProduct_level μ π j hn hc f
    (fun p q hpq g h => ((hcomm p q hpq g h).map π).eq)
  let Q := kpJointFixedProjection π j X (fun p => U p)
  have hq : Q * (T * P) = T * P := by
    refine ContinuousLinearMap.ext fun x => kpJointFixedProjection_eq_self π j X _ ⟨?_, ?_⟩
    · change (T * P) x ∈ X
      rw [← hp.eq]
      exact X.starProjection_apply_mem _
    · intro p g hg
      exact DFunLike.congr_fun (hU p g hg) (P x)
  change IsTraceClass (T * (P * B * P)) ∧ ∀ x, (T * (P * B * P)) x ∈ X
  rw [← mul_assoc, ← (hp.mul_left hb).eq, mul_assoc (P * B)]
  refine ⟨?_, fun x => X.starProjection_apply_mem _⟩
  rw [← hq, ← mul_assoc]
  exact isTraceClass_precomp _ _ (ht U)

end Langlands.KazhdanPatterson
