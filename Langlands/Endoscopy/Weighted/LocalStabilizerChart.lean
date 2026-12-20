import Langlands.Endoscopy.Weighted.LocalLieFamily
import Langlands.Endoscopy.Weighted.ToralCentralizers
import Langlands.Endoscopy.Weighted.WeylUnitCentralizer

/-! # Centralizer charts at all ordinary representatives of a local Lie sum -/

noncomputable section
namespace Langlands.Endoscopy.Weighted

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme MulAction
open Langlands.AlgebraicGeometry.PointTopology Nonstandard Langlands.Ngo.Nonstandard GeometricLie
open scoped CategoryTheory.MonObj RationalLie

universe u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

/-- At each rational endpoint, the Levi centralizer has a chart for the
original toral representative. Its inclusion identifies its rational points
with the ambient stabilizer, also after changing the model by an isomorphism. -/
def LocalStabilizerChartStatement {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {Γ : Type*} [Group Γ] [Finite Γ] {D : BasedDatum}
    {π : UnramifiedQuotient F Γ} {ρ : Γ →* D.datum.Aut} {S : Set D.I}
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {C : LocalLevi π ρ S} {e : V ≃ₗ[ℝ] RealCocharacters D}
    (U : LocalLieFamily C e) : Prop :=
  WeylUnitCentralizerStatement _ C.P.toSplitPinning →
  ∀ (b : RegularParameter π ρ S) (X : ToralPoint D (SeparableClosure F)), toralOrbit S X = b.val →
  ∀ (c : LeviClasses (U.y b)),
  ∃ (T : CommGroupScheme (Spec (CommRingCat.of F))) (j : T.toGrp ⟶ C.M)
    (d : D.X ≃ₗ[ℤ] geometricCharacters T),
    IsAffine T.X.left ∧ IsMaximalTorus j ∧
    (Lie.elementCentralizer C.M (endpoint (SeparableClosure F) C.M (U.y b)
      ((U.orbit b).A.repr c)).toMul).IsRepresentedBy j ∧
    ToralChart S ρ π.proj X d ∧
    ∀ (T' : CommGroupScheme (Spec (CommRingCat.of F))) [IsAffine T'.X.left] (f : T' ≅ T),
      letI : TopologicalSpace (rationalPoints T'.toGrp) := rationalPointTopology F T'.X
      ∃ g : rationalPoints T'.toGrp ≃ₜ* stabilizer (U.family.data b).G ((U.family.data b).point c),
        ∀ z, (g z).val = rationalPoints.map (CommGroupScheme.groupHom f.hom ≫ j ≫ C.i) z

end Langlands.Endoscopy.Weighted
