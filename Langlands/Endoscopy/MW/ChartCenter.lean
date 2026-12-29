import Langlands.Endoscopy.MW.MatrixCentre
import Langlands.Endoscopy.MW.ProductRealization
import Langlands.Endoscopy.MW.DualFace
import Langlands.Endoscopy.MW.CenterCocycle
import Langlands.Endoscopy.MW.CenterQuotient

/-! # Fixed dual centers in the chart of a triplet -/

noncomputable section
open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open scoped CategoryTheory.MonObj

namespace Langlands.Endoscopy.MW
open Weighted Nonstandard Ngo LocalDuality SimultaneousTransfer Parameter

attribute [local instance] geometricAffine

/-- The standard face and the actual twisted subgroup have the same center
coordinates, including the action of the twist on the Weil-fixed part. -/
def ChartCenterStatement : Prop :=
  ∀ {F : Type} [Field F] [CharZero F] {G : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]
    {d : GaloisPinningData F (AlgebraicClosure F) G} {W : Type} [Group W] [TopologicalSpace W]
    {ρ : W →ₜ* (AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F)} (T : Triplet d ρ)
    (C : MatrixChart d ρ T.θ) (x : (pinningDatum d).X),
    (∀ a ∈ (pinningDatum d).simple, 0 ≤ (pinningDatum d).datum.coroot' a x) →
    (∀ w, (pinningStar d (ρ w)).val.weightEquiv x = x) →
    ((pinnedTwist d T.θ)⁻¹).val.weightEquiv x = x →
    ∀ M : DualSubgroup C.L, (∀ w, (C.σ w, w) ∈ M.group) →
    M.DefiningCocharacter (C.R.restrict (dualCocharacter (pinningDatum d) x)) →
    let φ := (pinningStar d).comp ρ.toMonoidHom
    Finite φ.range ∧ ∃ (S : StandardLevi (pinningDatum d) φ.range) (t : LeviTwist S)
      (B : LeviCenterChart M S) (e : S.fixed ≃* M.fixedCenter),
      S.ρ = φ.range.subtype ∧ S.J = {a ∈ (pinningDatum d).simple |
        (pinningDatum d).datum.coroot' a x = 0} ∧ t.θ = (pinnedTwist d T.θ)⁻¹ ∧
      B.torus = C.torusMatrix ∧ B.quotient = φ.rangeRestrict ∧
      ∀ z : S.fixed, (e z).val = C.torusMatrix z.val ∧
        (e (t.action z)).val = C.L.twist * (e z).val * C.L.twist⁻¹ ∧
        (z ∈ t.difference.ker ↔ (e z).val ∈ M.jointCenter) ∧
        (z.val ∈ pinnedFixedCentre (pinningDatum d) S.ρ ↔
          (e z).val ∈ Data.center C.L.toMatrixLGroup)

end Langlands.Endoscopy.MW
