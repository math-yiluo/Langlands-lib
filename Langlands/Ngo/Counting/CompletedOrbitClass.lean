import Langlands.Ngo.Counting.CompletedTorusWeights
import Langlands.Ngo.Counting.TransporterClass
import Langlands.Endoscopy.StableOrbit.FixedStabilizer

/-! # Orbit invariants on completed transporters -/

noncomputable section
set_option autoImplicit false
namespace Langlands.Ngo.Counting

open _root_.AlgebraicGeometry _root_.CategoryTheory GroupScheme GaloisPointComparison
open GaloisCocycle ActionStabilizer Endoscopy.StableOrbit MulAction
open scoped _root_.CategoryTheory.MonObj
open LocalGalois.Separable LocalGalois.Separable.UnramifiedCompletion
open ValuativeRel GroupTheory Endoscopy.TwistedConjugacy Endoscopy.LocalDuality

universe u v

set_option maxHeartbeats 1300000 in
/-- The image of the Galois orbit invariant is the twist of the Picard
class of the Frobenius coboundary of any transporter to the same section. -/
def AgreesOnTransporters (F K L : Type u) [Field F]
    [Field K] [Algebra F K]
    [Field L] [Algebra F L] (τ : Gal(L/F))
    (T : CommGroupScheme (Spec (.of F))) {P : Type v} [CommGroup P]
    (s : P ≃* P) (φ : rationalPoints (baseChanged F L T.toGrp) →* P)
    (e : TorusH1 F K T ≃* CommGroup.torsion (TwistCoinvariants s)) : Prop :=
  ∀ (G : GroupScheme (Spec (.of F))) [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
    (Z : Over (Spec (.of F))) [IsSeparated Z.hom] (b : SchemeAction G Z)
    (x : Over.mk (𝟙 (Spec (.of F))) ⟶ Z) (t : T.toGrp ≅ fibreGroup b x),
    let B := G.affinePoints (CommAlgCat.of F K)
    letI := galoisOnSections K Z
    letI := actionOnSections K b
    let E := coefficientStabilizerEquiv K b x t
    ∀ (p : Transporter B (fixedSection K x)),
      ∃ (z : Cocycle Gal(K/F) (affinePoints T.toGrp (CommAlgCat.of F K)))
        (hz : IsLocallyConstant z.val),
        (∀ σ, (E (z.val σ)).val = p.val⁻¹ * (σ • p.val)) ∧
        ∀ (y : Over.mk (𝟙 (Spec (.of F))) ⟶ Z) (g : G.affinePoints (CommAlgCat.of F L)),
          b.act p.val (fixedSection K x).val = (fixedSection K y).val →
          b.act g (fixedSection L x).val = (fixedSection L y).val →
          ∀ a : rationalPoints (baseChanged F L T.toGrp),
            g⁻¹ * (τ • g) = (coefficientStabilizerEquiv L b x t
              (baseChangeCoeffEquiv F L T.toGrp a)).val →
            (e (lcClass z hz)).val = twistClass s (φ a)

set_option maxHeartbeats 1500000 in
/-- Geometric Frobenius comparison with the character convention and the
transporter formula for all separated actions with the given torus stabilizer. -/
def CompletedOrbitClassStatement : Prop :=
  ∀ (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] (Fr : Gal(SeparableClosure F/F)),
    LocalGalois.SepClosed.absoluteResidueHom F (SeparableClosure F) Fr =
      Galois.FiniteField.geometricFrobenius 𝓀[F] →
    let K := SeparableClosure F
    let L := CompletedField F
    let I := separableInertia F
    let τ := completedFieldAut F (Fr.restrictNormal (inertiaFixedField F))
    ∃ hτ : ∀ z : L, τ z ∈ Set.range (algebraMap ↥𝒪[L] L) ↔ z ∈ Set.range (algebraMap ↥𝒪[L] L),
      ∀ (T : CommGroupScheme (Spec (.of F))) (_hT : IsTorus T.toGrp)
        (M : IntegralModel ↥𝒪[F] F T.toGrp) [GeometricallyConnected M.group.X.hom], M.IsSmooth →
        let s := picardAut M L τ hτ
        let A := affinePoints T.toGrp (CommAlgCat.of F K)
        ∃ (j : fixedGroup I A →* rationalPoints (baseChanged F L T.toGrp))
          (e : TorusH1 F K T ≃* CommGroup.torsion (TwistCoinvariants s))
          (c : TwistCoinvariants s ≃* Multiplicative (torusAction F K T).Coinvariants),
          IsCompletedPointMap F T.toGrp j ∧ IsFrobeniusComparison I Fr j s (picardClass M L) e ∧
          IsTwistCharacterComparison F K T s e c ∧
          AgreesOnTransporters F K L τ T s (picardClass M L) e

end Langlands.Ngo.Counting
