import Langlands.Stabilization.Singular.SemisimpleObstruction
import Langlands.Stabilization.Singular.ReferenceCount
import Langlands.Stabilization.Elliptic.AdelicRegrouping

/-! # The weighted orbital expansion in one semisimple elliptic class -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory
open Langlands.BaseChange Langlands.Global Langlands.GroupScheme Langlands.TraceFormula
open scoped CategoryTheory.MonObj Classical

namespace Langlands.Stabilization.Singular

open Elliptic Endoscopy.LocalDuality

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

attribute [local instance high] leftQuotientMeasurableSpace
attribute [local instance] leftQuotient_borelSpace

/-- The torus-target duality input at the rational lifts of a single geometric class. -/
def SemisimpleDatum.LiftDuality {F : Type} [Field F] [NumberField F]
    {G : GroupScheme (Spec (CommRingCat.of F))} (r : SemisimpleDatum F G) : Prop :=
  ∀ x : SectionPoints F G, ConjClasses.mk (extendSection F G (AlgebraicClosure F) x) =
    r.geometricClass → ∀ (I : GroupScheme (Spec (CommRingCat.of F)))
    (hI : IsConnectedReductive I) (i : I ⟶ G),
      (G.pointCentralizer x).IsRepresentedBy i → CocenterHasseDuality r.hG hI i r.d

/-- Change of index in (9.6.5) for a weight trivial on rational classes.
The count and obstruction criterion are conclusions of the arithmetic comparison. -/
def SemisimpleRegroupingStatement : Prop :=
  ∀ {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom] [IsSeparated G.X.hom] [QuasiCompact G.X.hom]
    (r : SemisimpleDatum F G) (hI : IsConnectedReductive r.I), IsSimplyConnected r.P →
    IsElliptic r.hH r.hJ r.j → r.LiftDuality →
    ∀ (e : Components (relativeAction r.hH r.hJ r.j) ≃* Components (centreAction hI)),
    r.IsComponentComparison e → ∀ E, r.FibreDuality e E →
    ∀ (dg : Measure (AdelicGroupPoints F G)) [dg.IsHaarMeasure]
      (m : RegularOrbitalMeasures (MonoidHom.id _) dg (adelicLocus F G r.geometricClass)),
    CentralizerMeasuresConjugate m → ∀ f : AdelicGroupPoints F G → ℂ,
    (∀ y : adelicLocus F G r.geometricClass,
      Integrable (twistedOrbitFunction (MonoidHom.id _) y.val f) (m.quotient y)) →
    ∀ (t : RationalRepresentatives F G r.geometricClass)
      (s : AdelicRepresentatives F G r.geometricClass),
    let O := orbitalValue m f ∘ adelicPoint F G r.geometricClass s
    let R := orbitalValue m f ∘ diagonalPoint F G r.geometricClass t
    (Function.support O).Finite →
    ∀ ε : AdelicClasses F G r.geometricClass → ℂ, (∀ c, ε (localize F G r.geometricClass c) = 1) →
    Finite r.parameters ∧ (Function.support R).Finite ∧
    ∃ ω : AdelicClasses F G r.geometricClass → r.parameters →* ℂˣ,
      (∀ a, r.HasAdelicObstruction e E a (ω a)) ∧
      let W := fun a κ => (ω a κ : ℂ) * ε a * O a
      (Function.support (Function.uncurry W)).Finite ∧
      ∀ [Fintype r.parameters],
        ((relativeTamagawa r.hH : ℝ) : ℂ) * (∑ᶠ c, R c) =
        ((relativeTamagawa r.hG : ℝ) : ℂ) * (∑ᶠ a, ∑ κ, W a κ)

end Langlands.Stabilization.Singular
