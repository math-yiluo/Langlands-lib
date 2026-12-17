import Langlands.Ngo.Counting.PicardPoints
import Langlands.Ngo.Counting.TorusComparison
import Langlands.BaseChange.Unitary.LangIntegralPointsStatement
import Langlands.Galois.FiniteField.Frobenius
import Langlands.Galois.Local.SeparableUnramifiedCompletedValuation

/-! # Galois classes and the completed local Picard quotient -/

noncomputable section
namespace Langlands.Ngo.Counting

open _root_.AlgebraicGeometry _root_.CategoryTheory GroupScheme GaloisPointComparison
open scoped _root_.CategoryTheory.MonObj
open LocalGalois.Separable LocalGalois.Separable.UnramifiedCompletion
open ValuativeRel BaseChange.Unitary Function GroupTheory Endoscopy.TwistedConjugacy
open Endoscopy.LocalDuality Representation Multiplicative

universe u

/-- The map from inertia invariants given by extension of points through
the unramified field and then its completion. -/
def IsCompletedPointMap (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] (G : GroupScheme (Spec (CommRingCat.of F)))
    (j : fixedGroup (separableInertia F) (G.affinePoints (CommAlgCat.of F (SeparableClosure F))) →*
      rationalPoints (baseChanged F (CompletedField F) G)) : Prop :=
  let U := inertiaFixedField F
  let L := CompletedField F
  ∃ i : U →ₐ[F] L, (∀ a, i a = ((fixedFieldEquiv F).symm a : CompletedField F)) ∧
    ∀ a, ∃ b : G.affinePoints (CommAlgCat.of F U),
      G.affinePointMap (CommAlgCat.ofHom U.val) b = a.val ∧
      G.affinePointMap (CommAlgCat.ofHom i) b = baseChangeCoeffEquiv F L G (j a)

set_option maxHeartbeats 900000 in
/-- Periodicity and descent on the quotient by the integral points of a
smooth model with connected special fibre. For a torus the component map
with Lang-surjective kernel gives the comparison with torsion twists. -/
def CompletedPicardStatement : Prop :=
  ∀ (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] (Fr : Gal(SeparableClosure F/F)),
    LocalGalois.SepClosed.absoluteResidueHom F (SeparableClosure F) Fr =
      Galois.FiniteField.geometricFrobenius 𝓀[F] →
    let K := SeparableClosure F
    let I := separableInertia F
    let L := CompletedField F
    let τ := completedFieldAut F (Fr.restrictNormal (inertiaFixedField F))
    ∃ hτ : ∀ z : L, τ z ∈ Set.range (algebraMap ↥𝒪[L] L) ↔ z ∈ Set.range (algebraMap ↥𝒪[L] L),
      ∀ (T : CommGroupScheme (Spec (CommRingCat.of F))) [IsAffine T.X.left]
        [LocallyOfFiniteType T.X.hom] (M : IntegralModel ↥𝒪[F] F T.toGrp)
        [Smooth M.group.X.hom] [ConnectedSpace (integralSpecialFibre F M.group).X.left],
        let A := affinePoints T.toGrp (CommAlgCat.of F K)
        let R := rationalPoints (baseChanged F L T.toGrp)
        let P := PicardPoints M L
        let s := picardAut M L τ hτ
        (∀ p : P, ∃ n : ℕ, 0 < n ∧ IsPeriodicPt s n p) ∧
        (∀ p : P, s p = p ↔ ∃ b, picardClass M L (rationalExtend F L T.toGrp b) = p) ∧
        ∃ j : fixedGroup I A →* R, IsCompletedPointMap F T.toGrp j ∧ Injective j ∧
          (∀ a b : fixedGroup I A, b.val = Fr • a.val →
            j b = rationalConjugate F L T.toGrp τ (j a)) ∧
          (IsTorus T.toGrp →
            let W := torusAction F K T
            let C := Multiplicative (Coinvariants (W.comp I.subtype))
            ∀ (sC : C ≃* C), (∀ m, sC (ofAdd (Coinvariants.mk (W.comp I.subtype) m)) =
              ofAdd (Coinvariants.mk (W.comp I.subtype) (W Fr m))) →
              ∀ (q : P →* C), Surjective q → (∀ p, q (s p) = sC (q p)) →
              (∀ k, q k = 1 → ∃ d, q d = 1 ∧ d * (s d)⁻¹ = k) →
              TrivialOnInertia I A ∧
                ∃! e : TorusH1 F K T ≃* CommGroup.torsion (TwistCoinvariants s),
                  IsFrobeniusComparison I Fr j s (picardClass M L) e)

end Langlands.Ngo.Counting
