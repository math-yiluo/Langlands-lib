import Langlands.Ngo.Counting.CompletedTorusComparison
import Langlands.Ngo.Counting.CompletedLang

/-! # The kernel criterion for twists of a local torus -/

noncomputable section
namespace Langlands.Ngo.Counting

open _root_.AlgebraicGeometry _root_.CategoryTheory GroupScheme GaloisPointComparison
open scoped _root_.CategoryTheory.MonObj
open LocalGalois.Separable LocalGalois.Separable.UnramifiedCompletion
open ValuativeRel GroupTheory Endoscopy.TwistedConjugacy
open Endoscopy.LocalDuality Endoscopy.Weighted Representation Multiplicative

universe u

set_option maxHeartbeats 1800000 in
/-- A torus class maps to the neutral class exactly when its completed
representative becomes a Frobenius coboundary. A smooth geometrically
connected integral model of the target gives an equivalent integrality test. -/
def CompletedTorusKernelStatement : Prop :=
  ∀ (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] (Fr : Gal(SeparableClosure F/F)),
    LocalGalois.SepClosed.absoluteResidueHom F (SeparableClosure F) Fr =
      Galois.FiniteField.geometricFrobenius 𝓀[F] →
    let K := SeparableClosure F
    let I := separableInertia F
    let L := CompletedField F
    let τ := completedFieldAut F (Fr.restrictNormal (inertiaFixedField F))
    ∃ hτ : ∀ z : L, τ z ∈ Set.range (algebraMap ↥𝒪[L] L) ↔ z ∈ Set.range (algebraMap ↥𝒪[L] L),
      ∀ (T : CommGroupScheme (Spec (CommRingCat.of F))) (_hT : IsTorus T.toGrp)
        (M : IntegralModel ↥𝒪[F] F T.toGrp) [GeometricallyConnected M.group.X.hom] (_hM : M.IsSmooth),
        let A := affinePoints T.toGrp (CommAlgCat.of F K)
        let s := picardAut M L τ hτ
        let φ := picardClass M L
        ∃ (j : fixedGroup I A →* rationalPoints (baseChanged F L T.toGrp))
          (e : TorusH1 F K T ≃* CommGroup.torsion (TwistCoinvariants s)),
          IsCompletedPointMap F T.toGrp j ∧ IsFrobeniusComparison I Fr j s φ e ∧
          ∀ (G : GroupScheme (Spec (CommRingCat.of F))) [IsAffine G.X.left]
            [LocallyOfFiniteType G.X.hom] (f : T.toGrp ⟶ G),
            let i := affinePointsTarget T.toGrp f (CommAlgCat.of F K)
            let t := rationalPoints.map ((GroupScheme.baseChange (baseMap F L)).map f)
            let σ := rationalConjugate F L G τ
            ∃ hi : ∀ (v : Gal(K/F)) a, i (v • a) = v • i a,
              ∀ c z, (e c).val = twistClass s (φ z) →
                let h := mapH1 i hi c.val = neutral Gal(K/F) (G.affinePoints (CommAlgCat.of F K))
                (h ↔ ∃ g, g⁻¹ * σ g = t z) ∧
                ∀ (N : IntegralModel ↥𝒪[F] F G) [GeometricallyConnected N.group.X.hom],
                  N.IsSmooth → (h ↔ ∃ g, g⁻¹ * t z * σ g ∈ (N.baseChangeValued L).integralPoints)

end Langlands.Ngo.Counting
