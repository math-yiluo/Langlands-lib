import Langlands.Stabilization.Singular.SemisimpleSignSupport
import Langlands.Stabilization.Singular.SemisimpleFiniteness

/-! # The global signed expansion before grouping by endoscopy -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory
open Langlands.BaseChange Langlands.Global Langlands.GroupScheme Langlands.TraceFormula
open scoped CategoryTheory.MonObj Classical

namespace Langlands.Stabilization.Singular
open Elliptic Endoscopy.LocalDuality

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000

attribute [local instance high] leftQuotientMeasurableSpace
attribute [local instance] leftQuotient_borelSpace

/-- Arithmetic data for a single elliptic geometric class. The component
comparison, duality maps and their laws are specified independently of tests. -/
structure EllipticPresentation (F : Type) [Field F] [NumberField F]
    (G : GroupScheme (Spec (CommRingCat.of F))) where
  r : SemisimpleDatum F G
  hI : IsConnectedReductive r.I
  hP : IsSimplyConnected r.P
  elliptic : IsElliptic r.hH r.hJ r.j
  lifts : r.LiftDuality
  e : Components (relativeAction r.hH r.hJ r.j) ≃* Components (centreAction hI)
  comparison : r.IsComponentComparison e
  E : AdelicEvaluations hI
  duality : r.FibreDuality e E

/-- The expansion holds over any family of distinct geometric classes,
with the same obstruction characters for all tests and measures. -/
def SignedExpansionStatement : Prop :=
  ∀ {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom] [IsSeparated G.X.hom] [QuasiCompact G.X.hom]
    (hG : IsConnectedReductive G) {Z : Type} (p : Z → EllipticPresentation F G),
    Function.Injective (fun z => (p z).r.geometricClass) →
    ∃ ω : ∀ z, AdelicClasses F G (p z).r.geometricClass → (p z).r.parameters →* ℂˣ,
      (∀ z, Finite (p z).r.parameters ∧ ∀ a,
        (p z).r.HasAdelicObstruction (p z).e (p z).E a (ω z a) ∧
        (p z).r.HasClassSign a ((p z).r.classSign a)) ∧
      ∀ (dg : Measure (AdelicGroupPoints F G)) [dg.IsHaarMeasure]
        (m : ∀ z, RegularOrbitalMeasures (MonoidHom.id _) dg
          (adelicLocus F G (p z).r.geometricClass)),
        (∀ z, CentralizerMeasuresConjugate (m z)) →
        ∀ f : AdelicGroupPoints F G → ℂ, Continuous f → HasCompactSupport f →
        ∀ (t : ∀ z, RationalRepresentatives F G (p z).r.geometricClass)
          (s : ∀ z, AdelicRepresentatives F G (p z).r.geometricClass),
        let O := fun z => orbitalValue (m z) f ∘ adelicPoint F G (p z).r.geometricClass (s z)
        let R := fun z => orbitalValue (m z) f ∘ diagonalPoint F G (p z).r.geometricClass (t z)
        let B := fun z => (p z).r.kappaOrbitalSum (ω z) (O z)
        (Function.support (fun a : Σ z, AdelicClasses F G (p z).r.geometricClass => O a.1 a.2)).Finite ∧
        (Function.support (fun c : Σ z, RationalClasses F G (p z).r.geometricClass => R c.1 c.2)).Finite ∧
        (Function.support (fun b : Σ z, (p z).r.parameters => B b.1 b.2)).Finite ∧
        (∑ᶠ c : Σ z, RationalClasses F G (p z).r.geometricClass,
          ((relativeTamagawa (p c.1).r.hH : ℝ) : ℂ) * R c.1 c.2) =
        ((relativeTamagawa hG : ℝ) : ℂ) * ∑ᶠ b : Σ z, (p z).r.parameters, B b.1 b.2

end Langlands.Stabilization.Singular
