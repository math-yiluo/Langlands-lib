import Langlands.Cohomology.ContractibleConstantSheaf
import Langlands.Cohomology.SingularCochainSheaf.ContractibleStatement
import Langlands.Cohomology.SingularCochainSheaf.ResolutionStatement
import Langlands.Cohomology.SingularCochainSheaf.AcyclicStatement
import Langlands.Cohomology.SingularCochainSheaf.GlobalSectionsStatement

/-! # Reduction of the acyclicity of constant sheaves on contractible spaces to singular cochains -/

namespace Langlands.Cohomology

universe u

/-- **Reduction to the singular-cochain comparison.** Acyclicity of the singular cochains of a
contractible space, the resolution of the constant sheaf by the sheafified singular cochains on
a strongly locally contractible space, the acyclicity of its terms and the computation of its
global sections on a paracompact Hausdorff space together imply that a constant module sheaf on
a contractible, strongly locally contractible paracompact Hausdorff space has vanishing positive
ordinary cohomology. -/
def ContractibleConstantSheafAcyclicityReductionStatement : Prop :=
  ContractibleSingularCochainStatement.{u} →
    SingularCochainSheafResolutionStatement.{u} →
      SingularCochainSheafAcyclicStatement.{u} →
        SingularCochainGlobalSectionsStatement.{u} →
          ContractibleConstantSheafAcyclicityStatement.{u}

end Langlands.Cohomology
