import Langlands.Endoscopy.Weighted.CentralizerModel
import Langlands.Endoscopy.Weighted.IntegralFixed

/-! # Integral models of the two connected centralizers in a twisted Levi pair -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj ValuativeRel

namespace Langlands.Endoscopy.Weighted
open GroupScheme

universe u v w

attribute [local instance] twistedLeviTopology

/-- The restriction of the adjoint action of the twisted point to the original Levi. -/
def CentralizerPoint.leviAdjoint {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {G M : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom G.X.hom] {X : Type v} {B : TwistedSpace (rationalPoints G) X}
    {U : TwistedUnit B} {m : M ⟶ G} {T : TwistedLeviModel B U m}
    {H : Type w} [Group H] [TopologicalSpace H] {i : rationalPoints G →* H} {j : X → H}
    (P : CentralizerPoint T i j) : Aut M :=
  Aut.of (T.δM ≪≫ M.innerIso P.x)

/-- The connected centralizers in the Levi and the ambient group admit compatible
reductive models with integral points given by intersection. -/
def LeviIntersectionStatement : Prop :=
  ∀ {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {G M : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
    {X : Type v} {B : TwistedSpace (rationalPoints G) X} {U : TwistedUnit B} {m : M ⟶ G}
    {T : TwistedLeviModel B U m} {H : Type w} [Group H] [TopologicalSpace H]
    {i : rationalPoints G →* H} {j : X → H} (P : CentralizerPoint T i j),
    m ≫ P.adjoint.hom = P.leviAdjoint.asIso.hom ≫ m ∧
    ∃ (L : GroupScheme (Spec (CommRingCat.of F))) (l : L ⟶ M) (f : L ⟶ P.D),
      IsConnectedFixed P.leviAdjoint l ∧ f ≫ P.incl = l ≫ m ∧
      ∃ (N : LocalFieldIntegralModel F P.D) (R : LocalFieldIntegralModel F L)
        (a : N.Hom T.ambient P.incl) (b : R.Hom T.levi l),
        IsReductive N.group ∧ IsReductive R.group ∧
        IsClosedSubgroup a.hom ∧ IsClosedSubgroup b.hom ∧ Nonempty (R.Hom N f) ∧
        N.integralPoints = U.K.comap (rationalPoints.map P.incl) ∧
        R.integralPoints = T.levi.integralPoints.comap (rationalPoints.map l) ∧
        R.integralPoints = N.integralPoints.comap (rationalPoints.map f)

end Langlands.Endoscopy.Weighted
