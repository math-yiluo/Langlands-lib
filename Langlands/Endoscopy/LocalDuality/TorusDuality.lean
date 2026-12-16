import Langlands.Endoscopy.LocalDuality.FiniteTorus

/-! # Local duality of tori and its naturality -/

noncomputable section

namespace Langlands.Endoscopy.LocalDuality

open _root_.AlgebraicGeometry _root_.CategoryTheory GroupScheme
open scoped _root_.CategoryTheory.MonObj

universe u

section Characterization

variable (F K : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [Field K] [Algebra F K] [IsSepClosure F K]
  (T : CommGroupScheme (Spec (CommRingCat.of F)))

/-- The class map takes values in torsion coinvariants and is normalized by
all fixed characters, using the evaluation cup and the local invariant. -/
def IsTorusClassMap (d : TorusH1 F K T ≃* TorusClasses F K T) : Prop :=
  ∀ (κ : fixedDual (torusAction F K T)) (y : TorusH1 F K T) (v : ℂˣ),
    torsionRestriction (torusAction F K T) κ (d y) = v ↔ HasTorusValue F K T κ y v

/-- Components act by the characters specified by the evaluation cup. -/
def IsTorusDuality (e : Components (torusAction F K T) ≃* (TorusH1 F K T →* ℂˣ)) : Prop :=
  ∀ (κ : fixedDual (torusAction F K T)) (y : TorusH1 F K T) (v : ℂˣ),
    e (component (torusAction F K T) κ) y = v ↔ HasTorusValue F K T κ y v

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

end Characterization

/-- Local Tate–Nakayama duality and its functoriality for tori, with no
restriction on the characteristic or on the ramification of a splitting field. -/
def TorusDualityStatement : Prop :=
  ∀ (F K : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [Field K] [Algebra F K] [IsSepClosure F K]
    (T : CommGroupScheme (Spec (CommRingCat.of F))), IsTorus T.toGrp →
    TorusDualityAt F K T ∧ ∀ U : CommGroupScheme (Spec (CommRingCat.of F)),
      IsTorus U.toGrp → ∀ f : T ⟶ U, TorusNaturalityAt F K T U f

/-- Reduction of local torus duality to the calculation over a splitting field,
comparison of evaluation cups and the component group calculation. -/
def TorusDualityReductionStatement : Prop :=
  FiniteTorusDuality.{u} → TorusCupDescentStatement.{u} → ComponentDualityStatement.{u,u} →
    TorusDualityStatement.{u}

end Langlands.Endoscopy.LocalDuality
