import Langlands.Stabilization.Global.HeckeProper
import Langlands.Stabilization.Global.HeckeCorollary

/-! # The connected stabilization on one adelic component -/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 3500
set_option maxHeartbeats 1500000

open scoped Classical
open Langlands.Global Langlands.Endoscopy.Global
open Langlands.Stabilization.Ordinary.Spectral
open DiscreteInduction

namespace Langlands.Stabilization.Global
open HeckeSpectrum

universe w u
variable {F : Type} [Field F] [NumberField F] {ι : Type u} {A : Diagram.{w,u} F ι}

namespace HeckeDiagram

abbrev SelfClass (S : Setting F) := {c : S.Eell // IsSelf S c}
abbrev AllClasses (S : Setting F) := SelfClass S ⊕ ProperClass S

def elliptic (S : Setting F) : AllClasses S ≃ S.Eell := Equiv.sumCompl (IsSelf S)

/-- Data for putting back the quasisplit principal class. -/
structure Principal (D : HeckeDiagram A) (i : ι) where
  relevant : (A.site i).S.G.toMultipleGroup.IsQuasiSplit →
    (A.site i).S.IsEllipticRelevant (A.site i).S.principal
  unit : ∀ c, IsSelf (A.site i).S c → (A.site i).S.iota c = 1
  M : SelfClass (A.site i).S → HeckeMatching (D.X i) (D.X i)
  orbital : ∀ c, (M c).orbital = (D.X i).stable
  lifts : ∀ c, (M c).Lifts
  level : ∀ S, (D.X i).V ⊆ S → ∀ c, (M c).AtLevel S

namespace Principal
variable {D : HeckeDiagram A} {i : ι} (P : D.Principal i)

def self : Finset (SelfClass (A.site i).S) :=
  if h : (A.site i).S.G.toMultipleGroup.IsQuasiSplit then
    {⟨Setting.ClassesWith.mk (A.site i).S.principal (P.relevant h), h, P.relevant h, rfl⟩}
  else ∅

/-- The two parts of the index set carry the original elliptic weights. -/
def system : HeckeSystem (D.X i) (AllClasses (A.site i).S) where
  Y := Sum.elim (fun _ => D.X i) (D.proper i).Y
  M
    | .inl c => P.M c
    | .inr c => D.M i c
  iota e := ((A.site i).S.iota (elliptic _ e) : ℂ)
  active S := P.self.disjSum (D.active i S)

def forms (t : ℝ) : P.system.Forms
  | .inl _ => D.residual i t
  | .inr c => D.lower i t c

/-- Full elliptic summation and its evaluation on matching representatives. -/
structure Identity (t : ℝ) : Prop where
  sum : ∀ f : (D.X i).D.space, HasSum (fun e : (A.site i).S.Eell =>
    ((A.site i).S.iota e : ℂ) * A.evaluation i t ((D.C i).extend f) e) ((D.C i).invariant t f)
  transfer : ∀ e f g, (P.system.M e).Matches f g →
    A.evaluation i t ((D.C i).extend f) (elliptic _ e) = P.forms t e g
  support : ∀ S, (D.X i).V ⊆ S → ∀ f : (D.X i).Level S, ∀ e ∉ P.system.active S,
    A.evaluation i t ((D.C i).extend (includeLevel f)) (elliptic _ e) = 0
  finite : P.system.Total ((D.C i).invariant t) (P.forms t)

end Principal
end HeckeDiagram

/-- Arthur (3.2.3) in the connected component presentation, and the
stabilization input for comparison by Hecke classes. -/
def HeckeConnectedStatement : Prop :=
  HeckeProperStatement.{w,u} →
  ∀ {F : Type} [Field F] [NumberField F] {ι : Type u} {A : Diagram.{w,u} F ι}
    (D : HeckeDiagram A), D.Inputs → ∀ i (P : D.Principal i),
    (¬ (A.site i).S.G.toMultipleGroup.IsQuasiSplit →
      ∀ t, 0 ≤ t → HeckeDiagram.Comparison A i t) →
    (∀ t, 0 ≤ t → P.Identity t) ∧
    P.system.Stabilizes (D.C i).invariant (D.R i) P.forms

end Langlands.Stabilization.Global
