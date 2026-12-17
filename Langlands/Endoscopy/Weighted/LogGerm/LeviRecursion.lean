import Langlands.Endoscopy.Weighted.LogGerm

/-! # Logarithmic expansion by descent to complementary Levis -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.LogGerm

universe u
variable {I : Type} [Fintype I]

/-- Real span of the relative characters of an intermediate Levi. -/
def characterSpan (P : Finset (I → ℤ)) : Submodule ℝ (I → ℝ) :=
  Submodule.span ℝ ((fun α : I → ℤ => fun i => (α i : ℝ)) '' (P : Set (I → ℤ)))

/-- Multiplication by one root logarithm preserves power saving, with an
allowed loss in exponent. -/
def LogErrorStatement : Prop :=
  ∀ (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] (I : Type) [Fintype I]
    (S : Finset (I → ℤ)) (d : Torus F I → ℝ), IsRadius d →
    ∀ (α : I → ℤ), α ∈ S → ∀ (r : ℝ), 0 < r → ∀ f, SavingAt S d r f →
      SavingAt S d (r / 2) (monomial (fun _ : Fin 1 => α) * f)

/-- The union of two independent root families in disjoint spans is independent. -/
def DisjointProductStatement : Prop :=
  ∀ (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] (I : Type) [Fintype I]
    (P Q S : Finset (I → ℤ)), P ⊆ S → Q ⊆ S → Disjoint (characterSpan P) (characterSpan Q) →
    ∀ f ∈ positiveSpan F P, ∀ g ∈ positiveSpan F Q, f * g ∈ positiveSpan F S

/-- Linearity of expansions with their specified constant. -/
def ExpansionLinearStatement : Prop :=
  ∀ (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] (I : Type) [Fintype I]
    (S : Finset (I → ℤ)) (d : Torus F I → ℝ), IsRadius d →
    Expansion S d 0 0 ∧
    (∀ f g c e, Expansion S d f c → Expansion S d g e → Expansion S d (f + g) (c + e)) ∧
    (∀ f c, Expansion S d f c → ∀ z : ℂ, Expansion S d (z • f) (z * c))

/-- Rows indexed by ambient Levis containing a fixed starting Levi. `Term h`
indexes the strictly larger Levis inside `h`. `Partner h l` indexes the
complementary Levis contributing in descent for `l`. -/
structure LeviDiagram (S : Finset (I → ℤ)) where
  Ambient : Type
  roots : Ambient → Finset (I → ℤ)
  within : ∀ h, roots h ⊆ S
  Term : Ambient → Type
  [finiteTerm : ∀ h, Fintype (Term h)]
  larger : ∀ h, Term h → Ambient
  sub : ∀ h l, roots (larger h l) ⊆ roots h
  positive : ∀ h l, ∃ α ∈ roots (larger h l), α ≠ 0
  Partner : ∀ h, Term h → Type
  [finitePartner : ∀ h l, Fintype (Partner h l)]
  partner : ∀ h l, Partner h l → Ambient
  d : ∀ h l, Partner h l → ℝ
  subPartner : ∀ h l j, roots (partner h l j) ⊆ roots h
  disjoint : ∀ h l j, Disjoint (characterSpan (roots (larger h l)))
    (characterSpan (roots (partner h l j)))

attribute [instance] LeviDiagram.finiteTerm LeviDiagram.finitePartner

namespace LeviDiagram
variable {S : Finset (I → ℤ)} (D : LeviDiagram S)
variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

/-- Sum of the non-diagonal terms after descent. -/
def correction (b : D.Ambient → Torus F I → ℂ) (f : D.Ambient → Torus F I → ℂ)
    (h : D.Ambient) : Torus F I → ℂ := fun a =>
  ∑ l : D.Term h, b (D.larger h l) a *
    ∑ j : D.Partner h l, (D.d h l j : ℂ) * f (D.partner h l j) a

/-- Start with unshifted values and successively substitute in the descent rows. -/
def approximate (b : D.Ambient → Torus F I → ℂ) (c : D.Ambient → ℂ) :
    ℕ → D.Ambient → Torus F I → ℂ
  | 0, h => fun _ => c h
  | n + 1, h => (fun _ => c h) - D.correction b (approximate b c n) h

end LeviDiagram

/-- The root count bounds the substitutions needed in each row. The error is
measured on the common admissible domains, the products in the row's own roots. -/
def LeviRecursionStatement : Prop :=
  ∀ (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] (I : Type) [Fintype I]
    (S : Finset (I → ℤ)) (d : Torus F I → ℝ), IsRadius d →
    ∀ (D : LeviDiagram S) (b f : D.Ambient → Torus F I → ℂ) (c : D.Ambient → ℂ),
      (∀ h l, b (D.larger h l) ∈ positiveSpan F (D.roots (D.larger h l))) →
      (∀ h, Equivalent S d (fun _ => c h) (f h + D.correction b f h)) →
      (∀ h l j, (D.roots (D.partner h l j)).card < (D.roots h).card) ∧
      ∀ n h, (D.roots h).card ≤ n →
        D.approximate b c n h - (fun _ => c h) ∈ positiveSpan F (D.roots h) ∧
        Equivalent S d (f h) (D.approximate b c n h) ∧ Expansion S d (f h) (c h)

/-- The calculus and finite induction used for the ordinary part of II.4.7. -/
def LogarithmicDescentStatement : Prop :=
  LogErrorStatement.{u} ∧ DisjointProductStatement.{u} ∧ ExpansionLinearStatement.{u} ∧
    LeviRecursionStatement.{u}

end Langlands.Endoscopy.Weighted.LogGerm
