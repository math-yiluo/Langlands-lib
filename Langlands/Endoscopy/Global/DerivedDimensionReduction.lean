import Langlands.Endoscopy.Global.AuxiliaryInduction
import Langlands.GroupScheme.Lie.DerivedCorootDimensionStatement
import Langlands.Stabilization.StandardModel.SemisimpleCentralizerTorusStatement
import Langlands.Stabilization.StandardModel.MatrixRootSubgroupGenerationStatement
import Langlands.Stabilization.Elliptic.DualGroupQuasiSplitDeterminationStatement

/-! # Reduction of the derived dimension comparison to structure theory -/

noncomputable section

namespace Langlands.Endoscopy.Global.Realization

set_option autoImplicit false

/-- The comparison `Realization.DerivedDimensionStatement` of the derived dimensions of an
endoscopic group and of the components of a K-group, over every number field, follows from
five results on reductive groups: conjugacy of maximal tori in connected complex matrix
groups, the dimension of the derived group in terms of roots and coroots, self-centralizing
tori in the centralizer of a semisimple element, generation by a maximal torus and the root
subgroups, and the determination of a quasi-split group by its L-group.

This is a statement only; nothing is proved here. -/
def DerivedDimensionReductionStatement : Prop :=
  Stabilization.StandardModel.MatrixMaximalTorusConjugacyStatement →
    GroupScheme.DerivedLieDimensionCorootStatement.{0, 0} →
    Stabilization.StandardModel.SemisimpleCentralizerTorusCentralizerStatement →
    Stabilization.StandardModel.MatrixRootSubgroupGenerationStatement →
    Stabilization.Elliptic.DualGroupQuasiSplitDeterminationStatement →
    ∀ (F : Type) [Field F] [NumberField F], DerivedDimensionStatement (F := F)

end Langlands.Endoscopy.Global.Realization
