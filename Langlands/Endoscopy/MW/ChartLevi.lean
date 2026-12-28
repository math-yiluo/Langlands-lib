import Langlands.Endoscopy.MW.MatrixTriplet
import Langlands.Endoscopy.MW.DualFace
import Langlands.Endoscopy.MW.ProductRealization

/-! # Twisted Levi subgroups from invariant dual cocharacters -/

noncomputable section
open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open scoped CategoryTheory.MonObj

namespace Langlands.Endoscopy.MW
open Weighted Nonstandard Ngo LocalDuality SimultaneousTransfer Parameter

attribute [local instance] geometricAffine

/-- One chart for a triplet realizes the full twisted Levi subgroup
defined by any Weil- and twist-invariant dual cocharacter. -/
def ChartLeviStatement : Prop :=
  ∀ {F : Type} [Field F] [CharZero F] {G : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]
    (d : GaloisPinningData F (AlgebraicClosure F) G) {W : Type} [Group W] [TopologicalSpace W]
    [IsTopologicalGroup W] (ρ : W →ₜ* (AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F))
    (T : Triplet d ρ), ∃ C : MatrixChart d ρ T.θ,
      IsClosed (C.L.group : Set (ComplexGL C.L.n × W)) ∧ C.L.toMatrixLGroup.IsReductiveModel ∧
      NoNormalUnipotents C.L.dual ∧ C.L.dual = C.R.rationalMatrix.range ∧
      ∀ x : (pinningDatum d).X,
        (∀ w, (pinningStar d (ρ w)).val.weightEquiv x = x) →
        ((pinnedTwist d T.θ)⁻¹).val.weightEquiv x = x →
        let i := C.R.restrict (dualCocharacter (pinningDatum d) x)
        ∃ M : DualSubgroup C.L,
          M.group = C.L.group ⊓ (Subgroup.centralizer (Set.range i.rationalMatrix)).comap
            (MonoidHom.fst (ComplexGL C.L.n) W) ∧
          IsClosed (M.group : Set (ComplexGL C.L.n × W)) ∧ (∀ w, (C.σ w, w) ∈ M.group) ∧
          M.model.toMatrixLGroup.IsReductiveModel ∧ M.DefiningCocharacter i ∧ M.IsJointLevi

end Langlands.Endoscopy.MW
