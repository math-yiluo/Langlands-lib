import Langlands.Stabilization.Singular.SemisimpleRegrouping
import Langlands.Stabilization.Singular.SemisimpleCentralizer

/-! # Signed orbital sums in a semisimple geometric class -/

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

namespace SemisimpleDatum

variable {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  (r : SemisimpleDatum F G)

/-- Finiteness at the finite places, expressed before taking any product. -/
def FiniteSigns : Prop :=
  ∀ y : AdelicGroupPoints F G, r.InClass y →
    (Function.mulSupport fun v => signAt r.hG y (adeleFiniteEvaluation F v)).Finite

/-- The sign product on every representative of an adelic class. -/
def HasClassSign (a : AdelicClasses F G r.geometricClass) (ε : ℤˣ) : Prop :=
  ∀ y : AdelicGroupPoints F G, ConjClasses.mk y = a.val → HasAdelicCentralizerSign r.hG y ε

/-- The sign product evaluated on one representative, used under `FiniteSigns`. -/
def classSign (a : AdelicClasses F G r.geometricClass) : ℤˣ :=
  let y := Classical.choose a.val.exists_rep
  (∏ᶠ v, signAt r.hG y (adeleFiniteEvaluation F v)) *
    ∏ w, signAt r.hG y (adeleInfiniteEvaluation F w)

/-- The signed sum of the orbital values `O` weighted by the obstruction at `κ`. -/
def kappaOrbitalSum (ω : AdelicClasses F G r.geometricClass → r.parameters →* ℂˣ)
    (O : AdelicClasses F G r.geometricClass → ℂ) (κ : r.parameters) : ℂ :=
  ∑ᶠ a, (ω a κ : ℂ) * ((r.classSign a : ℤ) : ℂ) * O a

end SemisimpleDatum

/-- Descent of the sign, its normalizations and the signed form of (9.6.5),
with the finite character sum on the outside. -/
def SignedRegroupingStatement : Prop :=
  ∀ {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
    (r : SemisimpleDatum F G),
    (IsTorus r.H → r.FiniteSigns ∧ ∀ a, r.classSign a = 1) ∧
    (∀ c, r.classSign (localize F G r.geometricClass c) = 1) ∧
    (r.FiniteSigns → ∀ a ε, r.HasClassSign a ε ↔ ε = r.classSign a) ∧
    (r.FiniteSigns →
    ∀ [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom] [IsSeparated G.X.hom] [QuasiCompact G.X.hom]
    (hI : IsConnectedReductive r.I), IsSimplyConnected r.P →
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
    Finite r.parameters ∧ (Function.support R).Finite ∧
    ∃ ω : AdelicClasses F G r.geometricClass → r.parameters →* ℂˣ,
      (∀ a, r.HasAdelicObstruction e E a (ω a)) ∧
      (∀ a, r.HasClassSign a (r.classSign a)) ∧
      (Function.support (Function.uncurry fun a κ =>
        (ω a κ : ℂ) * ((r.classSign a : ℤ) : ℂ) * O a)).Finite ∧
      ∀ [Fintype r.parameters],
        ((relativeTamagawa r.hH : ℝ) : ℂ) * (∑ᶠ c, R c) =
        ((relativeTamagawa r.hG : ℝ) : ℂ) * ∑ κ, r.kappaOrbitalSum ω O κ)

end Langlands.Stabilization.Singular
