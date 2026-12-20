import Langlands.Endoscopy.Weighted.DiagramCentralizerModels
import Langlands.GroupScheme.Torus.LatticeBaseInvariants

/-! # The parabolic and Levi of a twisted centralizer -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj ValuativeRel

namespace Langlands.Endoscopy.Weighted

open GroupScheme

universe u v w

attribute [local instance] twistedLeviTopology

/-- The same cocharacter on the integral model's maximal torus cuts out
the prescribed parabolic with its Levi and their intersections with `G_η`. -/
def DiagramCentralizerFaceStatement : Prop :=
  ∀ {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F]
    {G M : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
    {X : Type v} {B : TwistedSpace (rationalPoints G) X} {U : TwistedUnit B} {m : M ⟶ G}
    (T : TwistedLeviModel B U m) {H : Type w} [Group H] [TopologicalSpace H]
    {i : rationalPoints G →* H} {j : X → H} (P : CentralizerPoint T i j)
    (C : CentralizerModel P),
    let p := (GroupScheme.baseChange (Spec.algebraMap ↥𝒪[F] F)).map T.p ≫
      T.ambient.genericIso.hom
    ∃ ν : cocharacterLattice C.torus,
      let χ := CommGroupScheme.groupHom ν ≫ C.t
      Dynamic.parabolic (χ ≫ P.incl) = SubgroupFunctor.range p ∧
      Dynamic.centralizer (χ ≫ P.incl) = SubgroupFunctor.range m ∧
      Dynamic.parabolic χ = (SubgroupFunctor.range p).comap P.incl ∧
      Dynamic.centralizer χ = (SubgroupFunctor.range m).comap P.incl ∧
      ∀ {L : GroupScheme (Spec (CommRingCat.of F))} (k : L ⟶ M),
        IsConnectedFixed P.leviAdjoint k →
        ∀ f : L ⟶ P.D, f ≫ P.incl = k ≫ m →
          (Dynamic.centralizer χ).IsRepresentedBy f


end Langlands.Endoscopy.Weighted
