import Langlands.Ngo.Counting.CompletedAction

/-! # Geometric orbits and stabilizer conjugation over the completed field -/

noncomputable section
set_option autoImplicit false
namespace Langlands.Ngo.Counting

open _root_.AlgebraicGeometry _root_.CategoryTheory GroupScheme GaloisPointComparison
open ActionStabilizer Endoscopy.StableOrbit LocalGalois.Separable.UnramifiedCompletion
open scoped _root_.CategoryTheory.MonObj

universe u

/-- The completed field and any separably closed extension give the same orbit
relation on rational sections with torus stabilizer. Any two transporters give
the same conjugation relation on rational stabilizer elements. -/
def CompletedOrbitStatement : Prop :=
  ∀ (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] (G : GroupScheme (Spec (.of F))) [IsAffine G.X.left]
    [LocallyOfFiniteType G.X.hom] (Z : Over (Spec (.of F))) [IsSeparated Z.hom]
    (b : SchemeAction G Z) (x y : Over.mk (𝟙 (Spec (.of F))) ⟶ Z)
    (T : CommGroupScheme (Spec (.of F))) (_hT : IsTorus T.toGrp)
    (_t : T.toGrp ≅ fibreGroup b x) (K : Type u) [Field K] [Algebra F K] [IsSepClosed K],
    let L := CompletedField F
    let A := fun p : G.affinePoints (CommAlgCat.of F K) =>
      b.act p (fixedSection K x).val = (fixedSection K y).val
    let B := fun g : G.affinePoints (CommAlgCat.of F L) =>
      b.act g (fixedSection L x).val = (fixedSection L y).val
    (Exists A ↔ Exists B) ∧
    ∀ p, A p → ∀ g, B g → ∀ h d : rationalPoints G, b.act h x = x →
      (sectionProjection K F ≫ d = p * (sectionProjection K F ≫ h) * p⁻¹ ↔
        sectionProjection L F ≫ d = g * (sectionProjection L F ≫ h) * g⁻¹)

end Langlands.Ngo.Counting
