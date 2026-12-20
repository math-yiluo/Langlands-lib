import Langlands.Ngo.Counting.CompletedPicard
import Langlands.Ngo.Counting.CompletedPoints

/-! # Descent for maps into completed unramified points -/

noncomputable section
namespace Langlands.Ngo.Counting

open _root_.AlgebraicGeometry _root_.CategoryTheory GroupScheme GaloisPointComparison
open scoped _root_.CategoryTheory.MonObj
open LocalGalois.Separable LocalGalois.Separable.UnramifiedCompletion
open Function ValuativeRel Endoscopy.TwistedConjugacy TwistedCoset

universe u

set_option maxHeartbeats 1000000 in
/-- Functoriality of the unramified embedding and reflection of membership
in its image by maps injective on completed points. -/
def CompletedPointSquare (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {G H : GroupScheme (Spec (CommRingCat.of F))}
    (f : G ⟶ H)
    (j : fixedGroup (separableInertia F) (G.affinePoints (CommAlgCat.of F (SeparableClosure F))) →*
      rationalPoints (baseChanged F (CompletedField F) G))
    (J : fixedGroup (separableInertia F) (H.affinePoints (CommAlgCat.of F (SeparableClosure F))) →*
      rationalPoints (baseChanged F (CompletedField F) H)) : Prop :=
  let i := G.affinePointsTarget f (CommAlgCat.of F (SeparableClosure F))
  let t := rationalPoints.map ((GroupScheme.baseChange (baseMap F (CompletedField F))).map f)
  (∀ a, ∃ b, i a.val = b.val ∧ t (j a) = J b) ∧
  (Injective t → ∀ b z, J b = t z → ∃ a, i a.val = b.val ∧ j a = z)

set_option maxHeartbeats 1200000 in
/-- Unique comparison of inertia invariants with periodic points for each
affine group of finite type, with rational descent and functoriality. -/
def CompletedPointDescentStatement : Prop :=
  ∀ (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] (G : GroupScheme (Spec (CommRingCat.of F)))
    [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom],
    let K := SeparableClosure F
    let I := separableInertia F
    let L := CompletedField F
    let B := G.affinePoints (CommAlgCat.of F K)
    (∃! j, IsCompletedPointMap F G j) ∧
    ∀ j, IsCompletedPointMap F G j →
      Injective j ∧
      (∀ (Fr : Gal(K/F)), LocalGalois.SepClosed.absoluteResidueHom F K Fr =
          Galois.FiniteField.geometricFrobenius 𝓀[F] →
        let σ := completedFieldAut F (Fr.restrictNormal (inertiaFixedField F))
        let s := rationalConjugate F L G σ
        (∀ a : fixedGroup I B, ∃ b, b.val = Fr • a.val ∧ j b = s (j a)) ∧
        (∀ z, (∃ n : ℕ, 0 < n ∧ IsPeriodicPt s n z) ↔ ∃ a, j a = z) ∧
        ∃ e : fixedGroup Gal(K/F) B ≃* rational s,
          (∀ b a, b.val = a.val → (e b).val = j a) ∧
          ∀ (p : rationalPoints G) b, b.val = baseChangeCoeffEquiv F K G
            (rationalExtend F K G p) → (e b).val = rationalExtend F L G p) ∧
      ∀ (H : GroupScheme (Spec (CommRingCat.of F))) [IsAffine H.X.left]
        [LocallyOfFiniteType H.X.hom] (f : G ⟶ H) J, IsCompletedPointMap F H J →
          CompletedPointSquare F f j J

end Langlands.Ngo.Counting
