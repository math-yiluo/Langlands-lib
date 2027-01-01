import Langlands.Stabilization.Local.WeightedPadic.DescentGeometry
import Langlands.Stabilization.Local.WeightedPadic.SemistandardCompact
import Langlands.GroupScheme.Rational.ParabolicPointConjugation

/-! # A measured factorization through a face centralizer -/

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.Local.WeightedPadic
open GroupScheme Endoscopy.SimultaneousTransfer
open scoped Endoscopy.SimultaneousTransfer.PointInstances

/-- Factor a twisted Levi embedding through the centralizer of a fixed central
cocharacter, retaining the ambient compact and the prescribed twisted origin. -/
def ApartmentFaceSourceStatement : Prop :=
  ∀ {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] {X N : SourceSpace F} (P : SourceLevi X N)
    {T : CommGroupScheme (Spec (CommRingCat.of F))} {i : T.toGrp ⟶ X.G} (t : T.toGrp ⟶ N.G),
    IsMaximalSplitTorus i → t ≫ P.L.levi ≫ P.L.incl = i →
    ∀ {K : Subgroup (rationalPoints X.G)}, SemistandardCompact i K →
    ∀ (ζ : cocharacterLattice T), IsCentral (CommGroupScheme.groupHom ζ ≫ t) →
      (CommGroupScheme.groupHom ζ ≫ t) ≫ N.α.hom = CommGroupScheme.groupHom ζ ≫ t →
    ∃ (Y : SourceSpace F) (L : SourceLevi X Y) (Q : SourceLevi Y N) (s : T.toGrp ⟶ Y.G),
      SameComposite P L Q ∧ IsMaximalSplitTorus s ∧ t ≫ Q.L.levi ≫ Q.L.incl = s ∧
      s ≫ L.L.levi ≫ L.L.incl = i ∧
      (Dynamic.centralizer (CommGroupScheme.groupHom ζ ≫ i)).IsRepresentedBy
        (L.L.levi ≫ L.L.incl) ∧
      L.L.chart.U = (Dynamic.unipotent (CommGroupScheme.groupHom ζ ≫ i)).rationalPoints ∧
      L.L.chart.K = K

#check ApartmentFaceSourceStatement

end Langlands.Stabilization.Local.WeightedPadic
