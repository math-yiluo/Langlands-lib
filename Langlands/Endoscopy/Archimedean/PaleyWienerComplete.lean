import Langlands.Endoscopy.Archimedean.PaleyWienerSpace

/-! # Fréchet spaces of fixed exponential type -/

noncomputable section
open TopologicalSpace

namespace Langlands.Endoscopy.Archimedean.PW

/-- The additive uniformity of the fixed radius topology. -/
@[instance_reducible] def Data.stageUniform {E : Type*} (P : Data E) (r : Radius) :
    UniformSpace (P.Stage r) := IsTopologicalAddGroup.rightUniformSpace (P.Stage r)

/-- At fixed radius the full family of weighted seminorms defines a
Hausdorff, first countable, complete locally convex space. -/
def StageCompleteStatement : Prop :=
  ∀ {E : Type*} (P : Data E) (r : Radius),
    T2Space (P.Stage r) ∧ FirstCountableTopology (P.Stage r) ∧
    @IsUniformAddGroup (P.Stage r) (P.stageUniform r) _ ∧
    @CompleteSpace (P.Stage r) (P.stageUniform r)

end Langlands.Endoscopy.Archimedean.PW
