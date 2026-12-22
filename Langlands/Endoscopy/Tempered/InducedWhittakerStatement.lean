import Langlands.Endoscopy.Tempered.FiniteLocalDetectionStatement
import Langlands.Endoscopy.Tempered.OuterPairingStatement
import Langlands.Endoscopy.Outer.WhittakerTraceStatement

/-! # Whittaker dimensions of the full induced representations -/

noncomputable section
namespace Langlands.Endoscopy.Tempered
open Langlands.Endoscopy.Classification Induction Whittaker
open scoped Classical

universe u v w i g r o a

namespace InducedWhittaker

def character {G H : Type g} [Group G] [Group H] {A : Subgroup G} {B : Subgroup H}
    (α : A →* ℂˣ) (β : B →* ℂˣ) : A.prod B →* ℂˣ :=
  (α.comp ((MonoidHom.fst A B).comp (A.prodEquiv B).toMonoidHom)) *
    (β.comp ((MonoidHom.snd A B).comp (A.prodEquiv B).toMonoidHom))

/-- The geometric hypotheses for heredity before selecting a representation. -/
def Cells {G M : Type g} [Group G] [TopologicalSpace G] [Group M]
    (P : Subgroup G) (q : P →* M) (δ : SmoothCharacter ℂ P)
    (U : Subgroup G) (χ : U →* ℂˣ) (N : Subgroup M) (ψ : N →* ℂˣ) : Prop :=
  IsClosed (P : Set G) ∧ IsClosed (U : Set G) ∧
  (∃ C : Set G, IsCompact C ∧ ∀ x : G, ∃ p : P, ∃ y ∈ C, (p : G) * y = x) ∧
  Jacquet.Localization.IsLimitOfCompactSubgroups U ∧ IsOpen (χ.ker : Set U) ∧
  HeredityGeometry P U q δ χ N ψ

variable (P : TablePlace.{u,v,w,i,g,r,o,a})

abbrev linearGroup := ∀ j, (P.R.linear.group (P.B.C.dim (P.p.gl j))).X

abbrev linearPart := FiniteTensor.external fun j =>
  ((P.R.linear.group (P.B.C.dim (P.p.gl j))).model (P.R.linear.rep (P.p.gl j))).representation

abbrev residualPart (b : P.residualOcc) := packetRep P.B P.p.residual b

open FiniteLocal

set_option maxHeartbeats 750000 in
/-- Use the open cell of the full group if the parabolic meets the other
component. Otherwise use the connected cell and a second translate. -/
def Branch (U : Subgroup (P.B.group P.x).X) (χ : U →* ℂˣ)
    (A : Subgroup (linearGroup P)) (α : A →* ℂˣ)
    (B : Subgroup (P.B.group P.p.residual).X) (β : B →* ℂˣ) : Prop :=
  (¬ P.parabolic ≤ P.H ∧
    Cells P.parabolic (model P).project (model P).half U χ (A.prod B) (character α β) ∧
    (∀ b, IsSmooth ((P.inducingAt b).comp (model P).project)) ∧
    ∃ a b : P.residualOcc, a ≠ b ∧ ∀ d,
      Nontrivial (functionals B β (residualPart P d)) ↔ d = a ∨ d = b) ∨
  (P.parabolic ≤ P.H ∧ ∃ (ε : (P.B.group P.x).X) (hU : U ≤ P.H),
    ε ∉ P.H ∧ ε * ε = 1 ∧ (∀ x : (P.B.group P.x).X, x ∈ P.H ∨ ∃ h : P.H, x = ε * h) ∧
    Outer.Preserves ε U χ ∧
    Cells (intersection P) (project P) (half P) (U.subgroupOf P.H)
      (χ.comp (Subgroup.subgroupOfEquivOfLe hU).toMonoidHom) (A.prod B) (character α β) ∧
    (∀ b, IsSmooth ((P.inducingAt b).comp (project P))) ∧
    ∃! b : P.residualOcc, Nontrivial (functionals B β (residualPart P b)))

end InducedWhittaker

open InducedWhittaker

/-- Count with residual occurrences, but bound each individual induction
on the support of the residual packet. -/
def InducedWhittakerStatement : Prop :=
  ∀ (P : TablePlace.{u,v,w,i,g,r,o,a}) [NonarchimedeanGroup (P.B.group P.x).X]
    [NonarchimedeanGroup P.H] (U : Subgroup (P.B.group P.x).X) (χ : U →* ℂˣ)
    (A : Subgroup (linearGroup P)) (α : A →* ℂˣ)
    (B : Subgroup (P.B.group P.p.residual).X) (β : B →* ℂˣ),
    Module.finrank ℂ (functionals A α (linearPart P)) = 1 →
    (∀ b, Outer.AtMostOne B β (residualPart P b)) → Branch P U χ A α B β →
    (∀ c : P.p.Class, FiniteDimensional ℂ (functionals U χ (P.R.ind P.p c)) ∧
      Module.finrank ℂ (functionals U χ (P.R.ind P.p c)) ≤
        (if P.parabolic ≤ P.H then 2 else 1)) ∧
    (∑ j : (P.B.packet P.p.residual).Occ,
      Module.finrank ℂ (functionals U χ
        (P.R.ind P.p ((P.B.packet P.p.residual).toSupport j)))) = 2

end Langlands.Endoscopy.Tempered
