import Langlands.Galois.Local.SeparableUnramifiedNormedCompletion
import Langlands.Galois.FiniteField.Frobenius
import Langlands.Ngo.Counting.CyclicCocycle
import Langlands.GroupScheme.GaloisPointDescent
import Langlands.Group.TwistedCoset

/-! # Periodic and rational points over the completed maximal unramified field -/

namespace Langlands.Ngo.Counting

open _root_.AlgebraicGeometry _root_.CategoryTheory GroupScheme
open scoped _root_.CategoryTheory.MonObj
open LocalGalois.Separable LocalGalois.Separable.UnramifiedCompletion
open ValuativeRel Function Endoscopy.TwistedConjugacy TwistedCoset GaloisPoint

universe u

/-- Geometric Frobenius lifts exist. Over the completed maximal unramified
field, periodic points of an affine group of finite type are the images of
inertia invariants. The embedding identifies the rational subgroups. -/
def CompletedPointsStatement : Prop :=
  ∀ (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F],
    let K := SeparableClosure F
    let I := separableInertia F
    let U := inertiaFixedField F
    let L := CompletedField F
    let f := LocalGalois.SepClosed.absoluteResidueHom F K
    let φ := Galois.FiniteField.geometricFrobenius 𝓀[F]
    (∃ Fr, f Fr = φ) ∧ ∀ Fr, f Fr = φ → IsFrobeniusLift I Fr ∧
      ∃ j : U →ₐ[F] L, (∀ a, j a = ((fixedFieldEquiv F).symm a : CompletedField F)) ∧
        ∀ (G : GroupScheme (Spec (CommRingCat.of F))) [IsAffine G.X.left]
          [LocallyOfFiniteType G.X.hom],
          let B := G.affinePoints (CommAlgCat.of F K)
          let A := fixedGroup I B
          let R := G.affinePoints (CommAlgCat.of F L)
          let s := MulDistribMulAction.toMulEquiv R (completedFieldAut F (Fr.restrictNormal U))
          ∃ (ρ : A ≃* A) (J : A →* R), (∀ a, (ρ a).val = Fr • a.val) ∧
            (∀ a, ∃ p : G.affinePoints (CommAlgCat.of F U),
              G.affinePointMap (CommAlgCat.ofHom U.val) p = a.val ∧
              G.affinePointMap (CommAlgCat.ofHom j) p = J a) ∧
            Injective J ∧ (∀ a, J (ρ a) = s (J a)) ∧
            (∀ x, (∃ n : ℕ, 0 < n ∧ IsPeriodicPt s n x) ↔ ∃ a, J a = x) ∧
            ∃ e : fixedGroup Gal(K/F) B ≃* rational s,
              (∀ b a, b.val = a.val → (e b).val = J a) ∧
              ∀ p b, b.val = extend F K G p → (e b).val = extend F L G p

end Langlands.Ngo.Counting
