import Langlands.MathlibBase
import Langlands.Correspondence.Laumon.CondensedGeometricFiberDerivedUnit
import Langlands.Correspondence.Laumon.CondensedGeometricFiberDerivedUnitOfSheafAcyclic
import Langlands.Correspondence.Laumon.CondensedGeometricFiberSheafAcyclicOfFrobeniusSequence
import Langlands.Correspondence.Laumon.CondensedGeometricFiberFrobeniusSequenceProof

/-! # Full faithfulness of Weil realization on bounded constructible complexes -/

universe u

namespace Langlands.Henniart.Laumon

/-- **Full faithfulness of Weil realization.** For every finite field `k`, prime `ℓ ≠ char k` and
separated `k`-scheme `X` of finite type, the Weil realization
`weilRealization k ℓ X : Dᵇc(X)⟦ℚ̄_ℓ⟧ ⥤ WeilComplex k ℓ X` is full and faithful. The Frobenius
exact sequence on the geometric fibre gives the sheaf-level unit and acyclicity statement, which
gives invertibility of the derived unit on bounded constructible complexes, which gives full
faithfulness. -/
theorem weilRealizationFullyFaithful : WeilRealizationFullyFaithfulStatement.{u} :=
  weilRealizationFullyFaithful_of_condensedDerivedUnit
    (condensedGeometricFiberDerivedUnit_of_sheafAcyclic
      (condensedGeometricFiberSheafAcyclic_of_frobeniusSequence
        condensedGeometricFiberFrobeniusSequence))

end Langlands.Henniart.Laumon
