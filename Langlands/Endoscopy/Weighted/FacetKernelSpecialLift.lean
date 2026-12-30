import Langlands.Endoscopy.Weighted.FacetKernelRefinement
import Langlands.Endoscopy.Weighted.FacetInclusionTorusActionProof
import Langlands.Endoscopy.Weighted.FacetGradeAction
import Langlands.Endoscopy.Weighted.FacetSubsystemLatticeProof

/-! # Lifting a grade-kernel action by a torus representative -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.Facet

universe i x y r u w
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option maxRecDepth 16000
set_option synthInstance.maxHeartbeats 150000

/-- The image of a grade-kernel element fixes all embedded grades. A torus
representative for its enclosing action therefore gives a lift at the base
position. -/
theorem kernelSpecialLift_of_inclusionTorusAction
    (h : InclusionTorusActionStatement.{i,x,y,r,u,w}) :
    KernelSpecialLiftStatement.{i,x,y,r,u,w} := by
  intro D I R R₀ S k _ _ F _ _ _ _ A B P V _ _ _ e W t t₀ v₀ v d N
    hp hn he h₀ hv he₀ h₀₀ hv₀ Y Y₀ Z Z₀ U U₀ i a ha
  have hc := subsystemLatticeStatement i.restricts Y₀.f Y.f
  have hfix : ∀ (d' : ℚ) (z : t.grade v d'),
      U₀.action d' (i.map a) (i.transport.gradeEmbedding v d' z) =
        i.transport.gradeEmbedding v d' z := by
    intro d' z
    have haz : U.action d' a z = z :=
      congrArg (fun σ : Equiv.Perm (t.grade v d') => σ z) (congrFun ha d')
    exact (i.embed_action hc a z).symm.trans (congrArg (i.transport.gradeEmbedding v d') haz)
  obtain ⟨b, hb, heq⟩ := h hp hn he h₀ hv he₀ h₀₀ hv₀ i (i.map a) hfix
  obtain ⟨x, hx, hx₀, hxe⟩ :=
    i.exists_gradePerm_lift_of_onTorus (i.map a) hfix b hb heq
  refine ⟨x, hx₀, ?_⟩
  change (U.gradePerm x, i.action d x) = (U.gradePerm a, i.action d a)
  exact Prod.ext (hx.trans ha.symm) (congrFun hxe d)

/-- Every enclosing grade action of the smaller grade kernel can be
realized in the intersection of that kernel with the base fixer. -/
theorem kernelSpecialLift : KernelSpecialLiftStatement.{i,x,y,r,u,w} :=
  kernelSpecialLift_of_inclusionTorusAction inclusionTorusAction

end Langlands.Endoscopy.Weighted.Facet
