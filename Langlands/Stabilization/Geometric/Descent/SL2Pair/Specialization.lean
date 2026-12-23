import Langlands.Stabilization.Geometric.Descent.SL2Pair.ModelMatching
import Langlands.Stabilization.Geometric.Descent.SL2Pair.OrbitalAdmissibility

/-! # Specialization at a quarter turn paired with a shear -/

noncomputable section

universe v w r v' w' r'

open CategoryTheory Langlands.Global Langlands.GroupScheme
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.Geometric.Descent.SL2Pair

set_option backward.isDefEq.respectTransparency false

/-- Geometric and orbital hypotheses at the explicit pair, evaluation of
both rational sums, and the resulting specialization of the coefficient
identities. Only the final comparison uses induction on the model. -/
def SpecializationStatement : Prop :=
  ∀ (hc : CentralizerStatement) (h : Hilbert90Statement.{0})
    (hr : RestrictedProductStatement.{0}) (hj : JordanStatement.{0})
    (_hd : DiscriminantStatement) (_hl : DescendantLevelsStatement.{0})
    (S : Finset (Place ℚ)) (hS : essentialPlaces ℚ ⊆ S)
    (T : GeometricTests (TrivialQuotient.globalCharacter (globalGroup ℚ h hr)) S)
    (U : GeometricTests (TrivialQuotient.globalCharacter (modelGlobal hc h hr)) S)
    (D : DistributionBasis (TrivialQuotient.globalCharacter (globalGroup ℚ h hr)) S T)
    (E : DistributionBasis (TrivialQuotient.globalCharacter (modelGlobal hc h hr)) S U)
    (C : CoefficientFamilies.{0,v',w',r'} D) (A : CoefficientFamilies.{0,v,w,r} E)
    (ha : ConjugationCompatible ((modelDescendant hc h hr S).testValues U)
      (E.invariantUnipAt ((modelGlobal hc h hr).indices S ())))
    (R : (modelSlice hc h hr S hj).GermTransport D E .ordinary)
    (m : OrbitalRatios hc h hr S hj hS D E)
    (_hn : m.Normalized R.ambient R.descendant m.scale),
    let G := globalGroup ℚ h hr
    let H := modelGlobal hc h hr
    let L := modelDescendant hc h hr S
    let e := D.orbital (quarterTurnOrbit h hr S hj hS).orbitalClass
    let α := modelIndex hc h hr S hj hS E
    let I := RationalFibre (TrivialQuotient.globalExtension G) (D.semisimple e)
    let d₀ := quarterTurnFibre hc h hr S hj hS D
    let rhs := fun b : I → ℂ => ∑ᶠ d : I, invariantWeight (component ℚ).reductive S
      (splitLevels ℚ) (quarterTurnRep d.val.2) * b d
    ¬ (component ℚ).Semisimple (gamma ℚ) ∧
    c ℚ ∉ Subgroup.center (rationalPoints (group ℚ)) ∧ (component ℚ).Elliptic (c ℚ) ∧
    modelShear ℚ ≠ 1 ∧ (H.component ()).Unipotent (modelShear ℚ) ∧
    ((group ℚ).pointCentralizer (c ℚ)).IsRepresentedBy (modelι ℚ) ∧
    HyperspecialOutside S (splitLevels ℚ) ∧
    HyperspecialOutside S (descendantLevels (component ℚ).reductive (c ℚ) (𝟙 _) (splitLevels ℚ) 1) ∧
    G.rationalAt S () (c ℚ) * L.inclusion (H.rationalAt S () (modelShear ℚ)) =
      G.rationalAt S () (gamma ℚ) ∧
    D.invariant e ≠ 0 ∧ E.invariant α ≠ 0 ∧
    D.admissibleΓ e ∧ e ∈ D.Γell ∧ e ∈ C.ΓEell ∧ e ∉ D.Γunip ∧
    E.admissibleΓ α ∧ α ∈ E.ΓellUnip ∧ α ∈ A.ΓEunip ∧ StrictlySmaller H G ∧
    (∀ a : ↥(E.ΓunipAt (H.indices S ())), MatchesQuarterTurn ha hj hS D a ↔
      a = modelLabel hc h hr S hj hS E) ∧
    ∀ (a : ↥(E.ΓunipAt (H.indices S ()))) (_hm : MatchesQuarterTurn ha hj hS D a)
      (b bE : I → ℂ)
      (_hb : b d₀ = L.normalizedRationalOrbit () (c ℚ) ha A.aEll a)
      (_hbE : bE d₀ = L.normalizedRationalOrbit () (c ℚ) ha A.aEndEll a),
      rhs b = A.aEll α ∧ rhs bE = A.aEndEll α ∧
      (C.aEll e = rhs b → C.aEll e = A.aEll α) ∧
      (C.aEndEll e = rhs bE → C.aEndEll e = A.aEndEll α) ∧
      ∀ (X : Set (EllipticCase.{0,v,w,r} ℚ)), modelCase hc h hr S E A ∈ X →
        InductionHypothesis G X → rhs bE = rhs b ∧
          (C.aEll e = rhs b → C.aEndEll e = rhs bE → C.aEndEll e = C.aEll e)

end Langlands.Stabilization.Geometric.Descent.SL2Pair
