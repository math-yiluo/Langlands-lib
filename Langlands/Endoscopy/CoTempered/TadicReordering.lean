import Langlands.Endoscopy.CoTempered.BadInduction

/-! # The occurrence argument for a product of Langlands heads -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification HarmonicAnalysis

universe g r l

namespace StandardModules
variable {Λ : Type l} (S : StandardModules.{g,r,l} Λ)

/-- Sum of squares of the doubled real exponents, counting the rank of each block. -/
def exponentSquare (m : HalfMultisegment Λ) : ℕ :=
  (m.map fun s => S.size s * s.mid.natAbs ^ 2).sum

/-- The squared exponent lengths attached to the three sets of Langlands quotients. -/
structure ExponentLengths (k : ℕ) (H H₀ : LocalGroup.{g}) where
  linear : (S.linear k).Irr.{g,r} → ℕ
  small : H₀.Irr.{g,r} → ℕ
  large : H.Irr.{g,r} → ℕ

variable {S} {H H₀ K K₀ : LocalGroup.{g}} {k : ℕ} {d m : HalfMultisegment Λ}

/-- The GL standard induction before passage to its head. -/
abbrev GLModel.induction (D : S.GLModel k d) :=
  D.model.ind (FiniteTensor.external fun j =>
    ((S.linear (S.size (D.seg j))).model (S.delta (D.seg j))).representation)

/-- Strict triangularity for one standard induction and its specified head. -/
def Leading {V : Type*} [AddCommGroup V] [Module ℂ V] (R : Representation ℂ H.X V)
    (w : H.Irr.{g,r} → ℕ) (n : ℕ) (π : H.Irr.{g,r}) : Prop :=
  HasHead R π ∧ w π = n ∧ ∀ ρ, Occurs R ρ → ρ = π ∨ w ρ < n

variable (w : S.ExponentLengths k H H₀)
    (A : ParabolicModel H.X ((S.linear k).X × H₀.X))

/-- The standard module identities used before taking either input head.
The support identity ranges over *all* composition factors of both input
standards. The central tempered induction is read through its submodules. -/
structure StandardReordering (D : S.GLModel k d) (U : S.Induced H₀ K₀ m)
    (T : S.Induced K K₀ (centralPart d)) (τ₀ : K₀.Irr.{g,r})
    (γ : (S.linear k).Irr.{g,r}) (π₀ : H₀.Irr.{g,r}) : Prop where
  gl : Leading D.induction w.linear (S.exponentSquare d) γ
  small : Leading (U.ind τ₀) w.small (S.exponentSquare m) π₀
  tempered : ∀ σ, CentralMember T τ₀ σ → K.Tempered σ
  exchange : ∃ L : S.Induced H K (m + S.positive d),
    Antitone (fun j => (L.seg j).mid) ∧
    (∀ σ, CentralMember T τ₀ σ →
      ∃ π, Leading (L.ind σ) w.large (S.exponentSquare (m + S.positive d)) π) ∧
    ∀ π : H.Irr.{g,r},
      (∃ (γ' : (S.linear k).Irr.{g,r}) (π₀' : H₀.Irr.{g,r}),
        Occurs D.induction γ' ∧ Occurs (U.ind τ₀) π₀' ∧
        Occurs (singleInd A γ' π₀') π) ↔
      ∃ σ, CentralMember T τ₀ σ ∧ Occurs (L.ind σ) π

/-- An inducing pair written using standard modules with the stated
triangularity and support identity. The residual groups may vary with the pair. -/
def HasReordering (γ : (S.linear k).Irr.{g,r}) (π₀ : H₀.Irr.{g,r}) : Prop :=
  ∃ (K K₀ : LocalGroup.{g}) (d m : HalfMultisegment Λ) (D : S.GLModel k d)
    (U : S.Induced H₀ K₀ m) (T : S.Induced K K₀ (centralPart d)) (τ₀ : K₀.Irr.{g,r}),
    m.Positive ∧ K₀.Tempered τ₀ ∧ Antitone (fun j => (U.seg j).mid) ∧
      StandardReordering w A D U T τ₀ γ π₀

/-- Reorderings are required only in the support of the two given standards.
No half-integrality for arbitrary irreducible classes is required. -/
def CoversPairs (D : S.GLModel k d) (U : S.Induced H₀ K₀ m) (τ₀ : K₀.Irr.{g,r}) : Prop :=
  ∀ (γ : (S.linear k).Irr.{g,r}) (π₀ : H₀.Irr.{g,r}),
    Occurs D.induction γ → Occurs (U.ind τ₀) π₀ → HasReordering w A γ π₀

end StandardModules
open StandardModules

/-- The squared exponent bound for every constituent of a single induction,
and the occurrence assertion of Tadić for any compatible choice of models. -/
def TadicReorderingStatement : Prop :=
  ∀ {Λ : Type l} (S : StandardModules.{g,r,l} Λ) {H H₀ : LocalGroup.{g}} {k : ℕ}
    (w : S.ExponentLengths k H H₀) (A : ParabolicModel H.X ((S.linear k).X × H₀.X)),
    (∀ ρ, S.deg (S.dual ρ) = S.deg ρ) →
    (∀ (γ : (S.linear k).Irr.{g,r}) (π₀ : H₀.Irr.{g,r}) (π : H.Irr.{g,r}),
      HasReordering w A γ π₀ → Occurs (singleInd A γ π₀) π →
        w.large π ≤ w.small π₀ + w.linear γ) ∧
    ∀ {K K₀ : LocalGroup.{g}} {d : HalfMultisegment Λ} (D : S.GLModel k d)
      (T : S.Induced K K₀ (centralPart d)),
      (∀ γ π₀ (m : HalfMultisegment Λ) (τ₀ : K₀.Irr.{g,r}) (U : S.Induced H₀ K₀ m),
        D.Head γ → m.Positive → K₀.Tempered τ₀ → Antitone (fun j => (U.seg j).mid) →
        HasHead (U.ind τ₀) π₀ →
          StandardReordering w A D U T τ₀ γ π₀ ∧ CoversPairs w A D U τ₀) →
      TadicOccurrence D A T

end Langlands.Endoscopy.CoTempered
