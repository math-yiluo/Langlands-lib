import Langlands.Endoscopy.LieKernel.Comparison
import Langlands.GroupScheme.Lie.FieldExtension
import Langlands.GroupScheme.Lie.SemisimpleElement

/-! # Stable Lie classes in a faithful geometric representation -/

namespace Langlands.Endoscopy.Tempered
open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Weighted Weighted.RationalLie LieKernel
open scoped _root_.CategoryTheory.MonObj GroupScheme.Lie.FieldLie Weighted.RationalLie

set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

/-- A faithful representation after scalar extension detects stable
conjugacy and realizes the toral Lie centralizer by commuting matrices. -/
def GeometricTangentStatement : Prop :=
  ∀ {F K : Type} [Field F] [CharZero F] [Field K] [Algebra F K] [IsAlgClosure F K]
    {G : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]
    {Idx : Type} [Fintype Idx] [DecidableEq Idx] (x : Space G),
    let H := (GroupScheme.baseChange (algebraBaseMap F K)).obj G
    ∀ ρ : MatrixRepresentation H Idx, Mono ρ.hom.hom →
      let X := fun y : Space G => ρ.tangentMatrix K (Lie.kernelFieldExtension (K := K) G y.toMul)
      let M := fun g : Lie.AffinePoints H K =>
        (ρ.affineMatrix (CommAlgCat.of (CommRingCat.of K) K) g : Matrix Idx Idx K)
      (∀ y, y ∈ stable G K x ↔ ∃ g, M g * X x = X y * M g) ∧
      (Regular G x →
        Module.End.IsSemisimple (Matrix.toLin' (X x)) ∧
        ∀ B C : Matrix Idx Idx K, B ∈ Set.range (ρ.tangentMatrix K) →
          C ∈ Set.range (ρ.tangentMatrix K) →
          Commute B (X x) → Commute C (X x) → Commute B C)

end Langlands.Endoscopy.Tempered
