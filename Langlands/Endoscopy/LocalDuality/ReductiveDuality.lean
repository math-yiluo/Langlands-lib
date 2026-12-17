import Langlands.Endoscopy.LocalDuality.EllipticProjection
import Mathlib.Algebra.Group.TransferInstance

/-! # Local duality in the algebraic fundamental group model of the dual centre -/

noncomputable section

namespace Langlands.Endoscopy.LocalDuality

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme
open GroupScheme.AlgebraicFundamentalGroup TwistedConjugacy
open scoped _root_.CategoryTheory.MonObj

universe u

section Characterization

variable (F K : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [Field K] [Algebra F K] [IsSepClosure F K]
  (G : GroupScheme (Spec (CommRingCat.of F))) (hG : IsConnectedReductive G)

/-- The class bijection must agree everywhere with the invariant defined by
lifting through a z-extension. -/
def IsReductiveClassMap (d : SchemeH1 F K G ≃ ReductiveClasses F K G hG) : Prop :=
  ∀ x, HasReductiveInvariant F K G hG x (d x)

/-- Complex characters for the abelian group structure transported along `d`. -/
abbrev ReductiveCharacters (d : SchemeH1 F K G ≃ ReductiveClasses F K G hG) :=
  letI := d.commGroup
  SchemeH1 F K G →* ℂˣ

/-- The character of a component is obtained by restricting a representative
of the fixed dual centre to the torsion coinvariants and evaluating on `d`. -/
def IsReductiveDuality (d : SchemeH1 F K G ≃ ReductiveClasses F K G hG)
    (e : Components (fundamentalGroupGalois F G K hG) ≃* ReductiveCharacters F K G hG d) : Prop :=
  ∀ (κ : fixedDual (fundamentalGroupGalois F G K hG)) (x : SchemeH1 F K G),
    e (component (fundamentalGroupGalois F G K hG) κ) x =
      torsionRestriction (fundamentalGroupGalois F G K hG) κ (d x)

/-- Finiteness, the canonical class bijection, its normalization at the
neutral class and the canonical duality isomorphism. -/
def ReductiveDualityAt : Prop :=
  Finite (SchemeH1 F K G) ∧ Finite (Components (fundamentalGroupGalois F G K hG)) ∧
    (∃! d, IsReductiveClassMap F K G hG d) ∧
    ∀ d, IsReductiveClassMap F K G hG d →
      (∀ x : SchemeH1 F K G, x.val = neutral _ _ ↔ d x = 1) ∧
      ∃! e, IsReductiveDuality F K G hG d e

/-- The transported group law is natural. The map on invariants is the one
induced by the integral algebraic fundamental group. -/
def ReductiveNaturalityAt (H : GroupScheme (Spec (CommRingCat.of F)))
    (hH : IsConnectedReductive H) (f : G ⟶ H) : Prop :=
  ∀ d d', IsReductiveClassMap F K G hG d → IsReductiveClassMap F K H hH d' →
    letI := d.commGroup
    letI := d'.commGroup
    (∀ x, d' (schemeH1Map F K f x) = reductiveClassesMap F K hG hH f (d x)) ∧
    ∀ x y, schemeH1Map F K f (x * y) = schemeH1Map F K f x * schemeH1Map F K f y

end Characterization

/-- Local duality for quasi-split groups, allowing ramification and either
characteristic of the nonarchimedean local field. -/
def ReductiveDualityStatement : Prop :=
  ∀ (F K : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [Field K] [Algebra F K] [IsSepClosure F K]
    (G : GroupScheme (Spec (CommRingCat.of F))) (hG : IsQuasiSplit G),
    ReductiveDualityAt F K G hG.isConnectedReductive ∧
    ∀ (H : GroupScheme (Spec (CommRingCat.of F))) (hH : IsQuasiSplit H) (f : G ⟶ H),
      ReductiveNaturalityAt F K G hG.isConnectedReductive H hH.isConnectedReductive f

/-- Assemble the natural injection, surjectivity and the component calculation.
Torus duality also gives normalization at the neutral class by torus inclusion. -/
def ReductiveDualityReductionStatement : Prop :=
  ComponentDualityStatement.{u,u} → TorusDualityStatement.{u} → ReductiveInvariant.{u} →
    ReductiveSurjectivity.{u} → ReductiveDualityStatement.{u}

end Langlands.Endoscopy.LocalDuality
