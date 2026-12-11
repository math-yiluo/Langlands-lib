import Langlands.Analysis.FrechetOpenMapping
import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Restrict

/-! # Closed graphs and continuous lifts between Fréchet spaces -/

noncomputable section

open Function Set Topology

namespace Langlands.Analysis

private theorem continuous_of_frechet_closed_graph {E F : Type*}
    [AddCommGroup E] [AddCommGroup F] [Module ℝ E] [Module ℝ F]
    [UniformSpace E] [UniformSpace F] [IsUniformAddGroup E] [IsUniformAddGroup F]
    [ContinuousSMul ℝ E] [ContinuousSMul ℝ F] [LocallyConvexSpace ℝ E] [LocallyConvexSpace ℝ F]
    [FirstCountableTopology E] [FirstCountableTopology F]
    [CompleteSpace E] [CompleteSpace F] [T2Space E] [BaireSpace E]
    (L : E →ₗ[ℝ] F) (hL : IsClosed (L.graph : Set (E × F))) : Continuous L := by
  let : CompleteSpace L.graph := hL.isComplete.completeSpace_coe
  let : IsUniformAddGroup L.graph := IsUniformAddGroup.comap L.graph.subtype
  let : FirstCountableTopology L.graph :=
    (IsInducing.subtypeVal (t := (L.graph : Set (E × F)))).firstCountableTopology
  let q : L.graph →L[ℝ] E :=
    (ContinuousLinearMap.fst ℝ E F).comp L.graph.subtypeL
  have hq : Surjective q := fun x => ⟨⟨(x, L x), rfl⟩, rfl⟩
  have hqOpen : IsOpenMap q := frechetOpenMapping _ _ q hq
  apply (hqOpen.isQuotientMap q.continuous hq).continuous_iff.mpr
  have heq : L ∘ q = Prod.snd ∘ (Subtype.val : L.graph → E × F) := by
    funext z
    exact ((L.mem_graph_iff z.val).mp z.property).symm
  rw [heq]
  exact continuous_snd.comp continuous_subtype_val

/-- A continuous linear map with values in the range of an injective map
into a Hausdorff space lifts continuously between Fréchet spaces. -/
def frechetClosedGraphLift {E F B : Type*}
    [AddCommGroup E] [AddCommGroup F] [AddCommGroup B]
    [Module ℂ E] [Module ℂ F] [Module ℂ B]
    [Module ℝ E] [Module ℝ F] [IsScalarTower ℝ ℂ E] [IsScalarTower ℝ ℂ F]
    [UniformSpace E] [UniformSpace F] [IsUniformAddGroup E] [IsUniformAddGroup F]
    [ContinuousSMul ℝ E] [ContinuousSMul ℝ F] [LocallyConvexSpace ℝ E] [LocallyConvexSpace ℝ F]
    [FirstCountableTopology E] [FirstCountableTopology F]
    [CompleteSpace E] [CompleteSpace F] [T2Space E] [BaireSpace E] [TopologicalSpace B] [T2Space B]
    (A : E →L[ℂ] B) (j : F →L[ℂ] B) (hj : Injective j)
    (hA : ∀ x, ∃ y, j y = A x) :
    {L : E →L[ℂ] F // ∀ x, j (L x) = A x} := by
  choose v hv using hA
  let L : E →ₗ[ℂ] F :=
    { toFun := v
      map_add' := fun x y => hj (by rw [hv, map_add, map_add, hv, hv])
      map_smul' := fun c x => hj (by simp only [RingHom.id_apply, hv, map_smul]) }
  have heq : ((L.restrictScalars ℝ).graph : Set (E × F)) =
      {z | j z.2 = A z.1} := by
    ext z
    simp only [SetLike.mem_coe, LinearMap.mem_graph_iff, mem_ofPred_eq]
    change z.2 = v z.1 ↔ j z.2 = A z.1
    rw [← hv z.1, hj.eq_iff]
  have hclosed : IsClosed ((L.restrictScalars ℝ).graph : Set (E × F)) := by
    rw [heq]
    exact isClosed_eq (j.continuous.comp continuous_snd) (A.continuous.comp continuous_fst)
  exact ⟨⟨L, continuous_of_frechet_closed_graph _ hclosed⟩, hv⟩

end Langlands.Analysis
