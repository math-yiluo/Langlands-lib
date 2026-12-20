import Langlands.Endoscopy.CoTempered.HighlyNonTempered

/-! # Standard data under irreducible induction by a general linear representation -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification HarmonicAnalysis
open scoped Classical

universe g r l o
namespace StandardModules
variable {Λ : Type l} (S : StandardModules.{g,r,l} Λ)

/-- The segments of the GL datum which are already tempered. -/
def centralPart (d : HalfMultisegment Λ) : HalfMultisegment Λ :=
  d.filter fun s => s.mid = 0

/-- Tadić's positive multisegment, allowing a conjugation on the cuspidal labels. -/
def positive (d : HalfMultisegment Λ) : HalfMultisegment Λ :=
  (d.filter fun s => s.mid ≠ 0).map fun s =>
    if s.mid < 0 then ⟨S.dual s.ρ, -s.mid, s.len⟩ else s

/-- A specified GL parabolic for the ordered GL standard module. -/
structure GLModel (k : ℕ) (d : HalfMultisegment Λ) where
  t : ℕ
  seg : Fin t → HalfSegment Λ
  enum : Finset.univ.val.map seg = d
  degree : ∑ j, S.size (seg j) = k
  order : Antitone (fun j => (seg j).mid)
  model : ParabolicModel (S.linear k).X (∀ j, (S.linear (S.size (seg j))).X)

variable {S} {d : HalfMultisegment Λ} {k : ℕ} {H H₀ K K₀ : LocalGroup.{g}}

/-- The chosen GL class is the head of this ordered induction. -/
def GLModel.Head (D : S.GLModel k d) (γ : (S.linear k).Irr.{g,r}) : Prop :=
  HasHead (D.model.ind (FiniteTensor.external fun j =>
    ((S.linear (S.size (D.seg j))).model (S.delta (D.seg j))).representation)) γ

/-- Normalized induction from a single GL factor and a classical factor. -/
abbrev singleInd {G : LocalGroup.{g}} (A : ParabolicModel H.X (G.X × H₀.X))
    (γ : G.Irr.{g,r}) (π₀ : H₀.Irr.{g,r}) :=
  A.ind (Langlands.Induction.BinaryTensor.external (G.model γ).representation
    (H₀.model π₀).representation)

/-- An irreducible subrepresentation of the induction of the central segments. -/
def CentralMember (T : S.Induced K K₀ (centralPart d)) (τ₀ : K₀.Irr.{g,r})
    (σ : K.Irr.{g,r}) : Prop :=
  ∃ i : (K.model σ).representation.IntertwiningMap (T.ind τ₀), Function.Injective i

/-- Occurrence as the quotient of an invariant subspace, with no assumption on the
universe of the induced space. -/
def Occurs {V : Type*} [AddCommGroup V] [Module ℂ V] (R : Representation ℂ H.X V)
    (π : H.Irr.{g,r}) : Prop :=
  ∃ (U : Subrepresentation R) (q : U.toRepresentation.IntertwiningMap
    (H.model π).representation), Function.Surjective q

/-- The occurrence assertion of Tadić's Proposition 1.3 for the specified models.
It is formulated separately from irreducibility and uses no multiplicity assertion. -/
def TadicOccurrence (D : S.GLModel k d)
    (A : ParabolicModel H.X ((S.linear k).X × H₀.X))
    (T : S.Induced K K₀ (centralPart d)) : Prop :=
  ∀ (γ : (S.linear k).Irr.{g,r}) (π₀ : H₀.Irr.{g,r}) (m : HalfMultisegment Λ)
    (τ₀ : K₀.Irr.{g,r}) (σ : K.Irr.{g,r}),
    D.Head γ → S.IsStandardModule π₀ m τ₀ → CentralMember T τ₀ σ →
      ∃ π : H.Irr.{g,r}, S.IsStandardModule π (m + S.positive d) σ ∧
        Occurs (singleInd A γ π₀) π

end StandardModules
open StandardModules

/-- If the full induction is irreducible, its tempered datum is the unique class
occurring in the central induction. The increment of the positive multisegment
depends only on the added GL data. -/
def BadInductionStatement : Prop :=
  ∀ {Λ : Type l} (S : StandardModules.{g,r,l} Λ) {H H₀ K K₀ : LocalGroup.{g}}
    {k : ℕ} {d : HalfMultisegment Λ} (D : S.GLModel k d)
    (A : ParabolicModel H.X ((S.linear k).X × H₀.X))
    (T : S.Induced K K₀ (centralPart d))
    (γ : (S.linear k).Irr.{g,r}) (π₀ : H₀.Irr.{g,r}) (m : HalfMultisegment Λ)
    (τ₀ : K₀.Irr.{g,r}) (π : H.Irr.{g,r}),
    TadicOccurrence D A T →
    (∀ (ρ : H.Irr.{g,r}) (a : HalfMultisegment Λ) (σ σ' : K.Irr.{g,r}),
      S.IsStandardModule ρ a σ → S.IsStandardModule ρ a σ' → σ = σ') →
    D.Head γ → S.IsStandardModule π₀ m τ₀ →
    Nonempty ((singleInd A γ π₀).Equiv (H.model π).representation) →
    ∀ {J : Type o} [Fintype J] [Nonempty J] (classes : J → K.Irr.{g,r}),
    Summands (T.ind τ₀) (fun j => (K.model (classes j)).representation) →
    ∃ τ : K.Irr.{g,r}, K.Tempered τ ∧ S.IsStandardModule π (m + S.positive d) τ ∧
      (∀ σ : K.Irr.{g,r}, CentralMember T τ₀ σ ↔ σ = τ) ∧ ∀ j, classes j = τ

end Langlands.Endoscopy.CoTempered
