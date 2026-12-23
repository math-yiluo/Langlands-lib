import Langlands.Ngo.Counting.CompletedOrbit
import Langlands.Ngo.Counting.CompletedSections
import Langlands.Ngo.LieOrbital

/-! # Completed Frobenius coordinates for rational orbits -/

noncomputable section
set_option autoImplicit false
namespace Langlands.Ngo.Counting

open _root_.AlgebraicGeometry _root_.CategoryTheory GroupScheme GaloisPointComparison
open GaloisCocycle ActionStabilizer Endoscopy.StableOrbit Endoscopy.TwistedConjugacy
open scoped _root_.CategoryTheory.MonObj
open LocalGalois.Separable LocalGalois.Separable.UnramifiedCompletion
open MulAction ValuativeRel TwistedCoset

universe u

set_option maxHeartbeats 1800000 in
/-- Simultaneous coordinates for fixed group elements and fixed sections.
They preserve the action, the geometric orbit with torus stabilizer and
conjugation along any pair of transporters to corresponding sections. -/
def CompletedOrbitDescentStatement : Prop :=
  ∀ (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] (Fr : Gal(SeparableClosure F/F)),
    LocalGalois.SepClosed.absoluteResidueHom F (SeparableClosure F) Fr =
      Galois.FiniteField.geometricFrobenius 𝓀[F] →
    ∀ (K : Type u) [Field K] [Algebra F K] [IsGalois F K] [IsSepClosed K]
      (G : GroupScheme (Spec (.of F))) [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom],
      let L := CompletedField F
      let τ := completedFieldAut F (Fr.restrictNormal (inertiaFixedField F))
      let B := G.affinePoints (CommAlgCat.of F K)
      let H := G.affinePoints (CommAlgCat.of F L)
      let σ := G.affinePointAut τ
      ∃ E : fixedGroup Gal(K/F) B ≃* rational σ,
        (∀ a, ∃ h : rationalPoints G, a.val = sectionProjection K F ≫ h ∧
          (E a).val = sectionProjection L F ≫ h) ∧
        ∀ (Z : Over (Spec (.of F))) [IsSeparated Z.hom] (b : SchemeAction G Z),
          letI := galoisOnSections K Z
          letI := actionOnSections K b
          letI := galoisOnSections L Z
          letI := actionOnSections L b
          let X := fixedPoints Gal(K/F) (cover F K ⟶ Z)
          let Y := {y : cover F L ⟶ Z // τ • y = y}
          (∀ (g : H) (y : cover F L ⟶ Z), τ • (g • y) = σ g • (τ • y)) ∧
          ∃ f : X ≃ Y,
            (∀ x, (f (fixedSection K x)).val = (fixedSection L x).val) ∧
            (∀ a : fixedGroup Gal(K/F) B, ∀ p q : X,
              a • p.val = q.val ↔ E a • (f p).val = (f q).val) ∧
            ∀ (x : Over.mk (𝟙 (Spec (.of F))) ⟶ Z)
              (T : CommGroupScheme (Spec (.of F))) (_hT : IsTorus T.toGrp)
              (_t : T.toGrp ≅ fibreGroup b x),
              let x₀ := fixedSection K x
              (∀ p : X, p.val ∈ orbit B x₀.val ↔ (f p).val ∈ orbit H (f x₀).val) ∧
              ∀ (p : Transporter B x₀) (g : H),
                g • (f x₀).val = (f ⟨p.val • x₀.val, p.property⟩).val →
                ∀ (a : stabilizer (rational σ) (f x₀).val) (z : fixedGroup Gal(K/F) B),
                  z.val = p.val * (E.symm a.val).val * p.val⁻¹ →
                  (E z).val = g * a.val.val * g⁻¹

end Langlands.Ngo.Counting
