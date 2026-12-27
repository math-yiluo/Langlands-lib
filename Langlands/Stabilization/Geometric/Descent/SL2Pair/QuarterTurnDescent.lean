import Langlands.Stabilization.Geometric.Descent.SL2Pair.RawQuarterTurn
import Langlands.Stabilization.Geometric.Descent.SL2Pair.CentralizerProof
import Langlands.Stabilization.Geometric.Descent.SL2Pair.JordanProof
import Langlands.Stabilization.Geometric.Descent.SL2Pair.Hilbert90Proof
import Langlands.Stabilization.Geometric.Descent.SL2Pair.GlobalProof
import Langlands.Stabilization.Geometric.Descent.SL2Pair.OrbitalAdmissibility

/-! # Invariant descent at the rational quarter turn paired with a shear -/

noncomputable section

open Langlands.Global Langlands.GroupScheme
open scoped Classical CategoryTheory.MonObj

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

universe v w r v' w' r'

namespace Langlands.Stabilization.Geometric.Descent.SL2Pair

/-- Invariant coefficient descent from the measured ordinary formula and central
projection. Only the comparison with the endoscopic sum needs smaller cases. -/
def QuarterTurnDescentStatement : Prop :=
  let G := globalGroup ℚ hilbert90 restrictedProduct
  let H := modelGlobal centralizer hilbert90 restrictedProduct
  let χ := TrivialQuotient.globalCharacter G
  let ζ := TrivialQuotient.globalCharacter H
  G.integralLevels () = splitLevels ℚ ∧ H.integralLevels () = modelLevels ∧
  ∀ (S : Finset (Place ℚ)) (hS : essentialPlaces ℚ ⊆ S)
    (T : GeometricTests χ S) (U : GeometricTests ζ S)
    (D : DistributionBasis χ S T) (E : DistributionBasis ζ S U)
    (C : CoefficientFamilies.{0,v',w',r'} D) (A : CoefficientFamilies.{0,v,w,r} E),
    let J := modelSlice centralizer hilbert90 restrictedProduct S jordan
    let p := quarterTurnOrbit hilbert90 restrictedProduct S jordan hS
    let e := D.orbital p.orbitalClass
    let l := modelLabel centralizer hilbert90 restrictedProduct S jordan hS E
    let I := RationalFibre (TrivialQuotient.globalExtension G) (D.semisimple e)
    let d₀ := quarterTurnFibre centralizer hilbert90 restrictedProduct S jordan hS D
    ¬ (component ℚ).Semisimple p.x ∧ (component ℚ).Elliptic p.s ∧
    D.admissibleΓ e ∧ e ∈ D.Γell ∧ e ∈ C.ΓEell ∧ e ∉ D.Γunip ∧
    E.admissibleΓ l.val ∧ l.val ∈ E.ΓellUnip ∧ l.val ∈ A.ΓEunip ∧
    (∀ (ha : ConjugationCompatible ((modelDescendant centralizer hilbert90 restrictedProduct S).testValues U)
        (E.invariantUnipAt (H.indices S ())))
      (R : J.GermTransport D E .ordinary) (hB : R.BasisOn (J.ordinaryFamily D e.1))
      (f : RawInvariant χ S) (a : RawInvariant ζ S),
      RawQuarterTurn hS R f a →
      f.Projection (q := TrivialQuotient.globalExtension G) C e (fun _ => splitLevels ℚ) →
      UnipotentSeries.RawSource A (fun _ => modelLevels) a →
      let rhs := fun (b : E.Γ → ℂ) (g : I → ℂ) =>
        quarterTurnSum hilbert90 restrictedProduct S jordan hS D
          (Function.update g d₀ (modelInnerSum ha R hB b))
      (modelLabelsEquiv ha R hB).symm
        (quarterTurnLabel centralizer hilbert90 restrictedProduct S jordan hS D) = l ∧
      C.aEll e = A.aEll l.val ∧ (∀ g, C.aEll e = rhs A.aEll g) ∧
      ∀ X : Set (EllipticCase.{0,v,w,r} ℚ),
        modelCase centralizer hilbert90 restrictedProduct S E A ∈ X →
        InductionHypothesis G X → C.aEll e = A.aEndEll l.val ∧
          ∀ g, C.aEll e = rhs A.aEndEll g)

end Langlands.Stabilization.Geometric.Descent.SL2Pair
