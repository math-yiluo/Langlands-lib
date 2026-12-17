import Langlands.Ngo.Counting.CompletedPicard
import Langlands.Ngo.Counting.NeutralPicard
import Langlands.Ngo.Local.CameralTransport
import Langlands.Endoscopy.Weighted.GeometricTorusClass

/-! # The component map for a smooth connected model of a torus -/

noncomputable section
namespace Langlands.Ngo.Counting

open _root_.AlgebraicGeometry _root_.CategoryTheory GroupScheme GaloisPointComparison
open scoped _root_.CategoryTheory.MonObj
open LocalGalois.Separable LocalGalois.Separable.UnramifiedCompletion
open ValuativeRel GroupTheory Endoscopy.TwistedConjugacy
open Endoscopy.LocalDuality Endoscopy.Weighted Representation Multiplicative

universe u

set_option maxHeartbeats 1500000 in
/-- With completed unramified coefficients, passage to the bounded model's
neutral quotient gives a surjection to inertia coinvariants. It has the
Kottwitz formula, is equivariant and has Lang-surjective kernel for every
positive power of geometric Frobenius. -/
def CompletedComponentStatement : Prop :=
  ∀ (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] (Fr : Gal(SeparableClosure F/F)),
    LocalGalois.SepClosed.absoluteResidueHom F (SeparableClosure F) Fr =
      Galois.FiniteField.geometricFrobenius 𝓀[F] →
    let K := SeparableClosure F
    let I := separableInertia F
    let L := CompletedField F
    let τ := completedFieldAut F (Fr.restrictNormal (inertiaFixedField F))
    ∀ (hτ : ∀ z : L, τ z ∈ Set.range (algebraMap ↥𝒪[L] L) ↔ z ∈ Set.range (algebraMap ↥𝒪[L] L))
      (T : CommGroupScheme (Spec (CommRingCat.of F))) (D : IntegralModel.BoundedTorusModel T)
      (M : IntegralModel ↥𝒪[F] F T.toGrp) [GeometricallyConnected M.group.X.hom] (hM : M.IsSmooth)
      (j : fixedGroup I (affinePoints T.toGrp (CommAlgCat.of F K)) →*
        rationalPoints (baseChanged F L T.toGrp)), IsCompletedPointMap F T.toGrp j →
      let Y := torusAction F K T
      let C := Multiplicative (Coinvariants (Y.comp I.subtype))
      let s := picardAut M L τ hτ
      let sC := Local.inertiaCoinvariantAction I Fr Y
      ∃ e : PicardPoints D.neutral L ≃* C,
        let q := e.toMonoidHom.comp (neutralProjection M D hM L)
        Endoscopy.Weighted.IsKottwitzComponentMap F T D.isTorus j (picardClass M L) q ∧
        Function.Surjective q ∧ (∀ p, q (s p) = sC (q p)) ∧
        ∀ n : ℕ, 0 < n → ∀ k, q k = 1 → ∃ d, q d = 1 ∧ d * (s^[n] d)⁻¹ = k

end Langlands.Ngo.Counting
