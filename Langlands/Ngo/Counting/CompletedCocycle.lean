import Langlands.Ngo.Counting.CompletedPicard

/-! # Frobenius conjugacy for unramified cocycles -/

noncomputable section
namespace Langlands.Ngo.Counting

open _root_.AlgebraicGeometry _root_.CategoryTheory GroupScheme GaloisPointComparison
open scoped _root_.CategoryTheory.MonObj
open LocalGalois.Separable LocalGalois.Separable.UnramifiedCompletion
open ValuativeRel Endoscopy.TwistedConjugacy

universe u

set_option maxHeartbeats 1200000 in
/-- Evaluation at a Frobenius lift detects equivalence of unramified
nonabelian cocycles. Every conjugator over the completion descends. -/
def CompletedCocycleStatement : Prop :=
  ∀ (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] (G : GroupScheme (Spec (CommRingCat.of F)))
    [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom],
    let K := SeparableClosure F
    let Γ := Gal(K/F)
    let I := separableInertia F
    let L := CompletedField F
    let B := G.affinePoints (CommAlgCat.of F K)
    (∀ x : B, IsLocallyConstant (fun g : Γ => g • x)) ∧
    ∀ (Fr : Γ), LocalGalois.SepClosed.absoluteResidueHom F K Fr =
        Galois.FiniteField.geometricFrobenius 𝓀[F] →
      let σ := completedFieldAut F (Fr.restrictNormal (inertiaFixedField F))
      let s := rationalConjugate F L G σ
      ∀ j, IsCompletedPointMap F G j →
        ∀ (z w : Cocycle Γ B), IsLocallyConstant z.val → IsLocallyConstant w.val →
          (∀ i : I, z.val i.val = 1) → (∀ i : I, w.val i.val = 1) →
          ∃ a b : fixedGroup I B, a.val = z.val Fr ∧ b.val = w.val Fr ∧
            (Quotient.mk (cohomologySetoid Γ B) z = Quotient.mk _ w ↔
              ∃ g, j b = g⁻¹ * j a * s g) ∧
            ∀ g, j b = g⁻¹ * j a * s g →
              ∃! u : fixedGroup I B, j u = g ∧
                ∀ v : Γ, w.val v = u.val⁻¹ * z.val v * (v • u.val)

end Langlands.Ngo.Counting
