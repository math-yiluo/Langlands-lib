import Langlands.AbelianScheme.GeometricChevalley
import Langlands.AbelianScheme.CommutativeChevalleyProof
import Langlands.AlgebraicGeometry.SmoothConnectedRelativeDimensionProof
import Langlands.GroupScheme.Rational.FppfQuotientAction

/-! # Dimensions of a smooth abelian quotient and its kernel -/

universe u

open CategoryTheory AlgebraicGeometry

namespace Langlands.AbelianScheme

/-- Smooth relative dimension adds along the quotient map and is preserved on
its fibre at the identity. Chevalley's theorem supplies at least one quotient. -/
theorem chevalleyDimensionFormula : ChevalleyDimensionFormulaStatement.{u} := by
  intro k _ _ G d hd hqc hconn
  have dimensions (A : AbelianScheme (Spec (CommRingCat.of k))) (q : G ⟶ A.toCommGroupScheme)
      (hq : IsGeometricChevalleyQuotient G A q) :
      ∃ δ a : ℕ, SmoothOfRelativeDimension δ (CommGroupScheme.hom q) ∧
        SmoothOfRelativeDimension δ (CommGroupScheme.kernel q).X.hom ∧
        A.HasRelativeDimension a ∧ d = δ + a := by
    obtain ⟨a, ha⟩ := Langlands.AlgebraicGeometry.smoothConnectedRelativeDimension _ _ A.X.hom
      A.smooth (GeometricallyConnected.connectedSpace_of_subsingleton A.X.hom)
    obtain ⟨δ, hδ⟩ := Langlands.AlgebraicGeometry.smoothConnectedRelativeDimension _ _
      (CommGroupScheme.hom q) hq.1 hconn
    refine ⟨δ, a, hδ, ?_, ha, GroupScheme.RelativeRoot.relativeDimension_eq G.X.hom hd ?_⟩
    · exact MorphismProperty.of_isPullback (P := @SmoothOfRelativeDimension δ)
        (GroupScheme.kernel_isPullback_scheme (CommGroupScheme.groupHom q)) hδ
    · rw [← Over.w (CommGroupScheme.groupHom q).hom.hom]
      infer_instance
  refine ⟨?_, dimensions⟩
  obtain ⟨A, q, hq⟩ := commutativeChevalley k G (SmoothOfRelativeDimension.smooth d G.X.hom)
    hqc hconn
  obtain ⟨δ, _, _, hK, _, _⟩ := dimensions A q hq
  exact ⟨δ, A, q, hq, hK⟩

end Langlands.AbelianScheme
