import Langlands.Endoscopy.TransferFactor.ArchFactors
import Langlands.Endoscopy.LocalDuality.TorusDuality

/-! # Tate–Nakayama duality at an infinite place -/

noncomputable section

open AlgebraicGeometry CategoryTheory Langlands.GroupScheme Langlands.Endoscopy.LocalDuality
open scoped CategoryTheory.MonObj

namespace Langlands.Endoscopy.TransferFactor.Arch

universe u

section Characterization

variable (F K : Type u) [Field F] [Field K] [Algebra F K]
  (T : CommGroupScheme (Spec (CommRingCat.of F)))

/-- The isomorphism with torsion coinvariants realizes sign evaluation. -/
def IsTorusClassMap (d : TorusH1 F K T ≃* TorusClasses F K T) : Prop :=
  ∀ (κ : fixedDual (torusAction F K T)) (y : TorusH1 F K T) (v : ℂˣ),
    torsionRestriction (torusAction F K T) κ (d y) = v ↔ HasSignValue F K T κ y v

/-- Components act by the characters specified by the sign representative. -/
def IsTorusDuality (e : Components (torusAction F K T) ≃* (TorusH1 F K T →* ℂˣ)) : Prop :=
  ∀ (κ : fixedDual (torusAction F K T)) (y : TorusH1 F K T) (v : ℂˣ),
    e (component (torusAction F K T) κ) y = v ↔ HasSignValue F K T κ y v

/-- Finiteness and both canonical isomorphisms. -/
def TorusDualityAt : Prop :=
  Finite (TorusH1 F K T) ∧ Finite (Components (torusAction F K T)) ∧
    (∃! d, IsTorusClassMap F K T d) ∧ ∃! e, IsTorusDuality F K T e

/-- The dual map on components agrees with pullback of characters on first
cohomology and sends each fixed point to the specified cocharacter pullback. -/
def TorusNaturalityAt (U : CommGroupScheme (Spec (CommRingCat.of F))) (f : T ⟶ U) : Prop :=
  ∃! p : Components (torusAction F K U) →* Components (torusAction F K T),
    (∀ κU : fixedDual (torusAction F K U), ∃ κ : fixedDual (torusAction F K T),
      IsDualPullback F K f κ κU ∧
      p (component (torusAction F K U) κU) = component (torusAction F K T) κ) ∧
    ∀ eT eU, IsTorusDuality F K T eT → IsTorusDuality F K U eU →
      ∀ c : Components (torusAction F K U), eT (p c) = (eU c).comp (torusH1Map F K f)

/-- Values on compatible classes and fixed points agree for any representatives. -/
def SignDescentAt (U : CommGroupScheme (Spec (CommRingCat.of F))) (f : T ⟶ U) : Prop :=
  ∀ (κ : fixedDual (torusAction F K T)) (κU : fixedDual (torusAction F K U)),
    IsDualPullback F K f κ κU → ∀ (y : TorusH1 F K T) (v w : ℂˣ),
      HasSignValue F K T κ y v → HasSignValue F K U κU (torusH1Map F K f y) w → v = w

end Characterization

/-- Archimedean torus duality, naturality and descent for the sign representative. -/
def TorusDualityStatement : Prop :=
  ∀ (F K : Type u) [Field F] [CharZero F] [Field K] [Algebra F K] [IsSepClosure F K],
    (Nonempty (F ≃+* ℝ) ∨ Nonempty (F ≃+* ℂ)) →
    ∀ (T : CommGroupScheme (Spec (CommRingCat.of F))), IsTorus T.toGrp →
      TorusDualityAt F K T ∧ ∀ U : CommGroupScheme (Spec (CommRingCat.of F)),
        IsTorus U.toGrp → ∀ f : T ⟶ U, TorusNaturalityAt F K T U f ∧ SignDescentAt F K T U f

end Langlands.Endoscopy.TransferFactor.Arch
