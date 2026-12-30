import Langlands.Endoscopy.Classification.LocalPrincipalIncidence

/-! # Matching at a cut without a condition on the input parameter -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Classification Classification.PrincipalCuts SimultaneousTransfer HarmonicAnalysis MeasureTheory
open scoped Classical
universe u v g r b d

namespace MixedSourceDescent

/-- Tests at a fixed central translate. The Levi and ambient tests have the
same coefficients. The normalized ambient coset uses the inverse square root
of the modulus at its center. -/
structure Expansion {G : LocalGroup.{g}} {M : LocalGroup.{b}} {θ : MulAut G.X} {τ : MulAut M.X}
    [NonarchimedeanGroup G.X] [NonarchimedeanGroup M.X]
    (P : Descent G θ M τ) (z : Subgroup.center M.X) (C : Set M.X)
    (φ : SchwartzBruhat M.X) (f : SchwartzBruhat G.X) where
  K : OpenSubgroup G.X
  compact : IsCompact (K : Set G.X)
  compactLevi : IsCompact (P.level K : Set M.X)
  ray : P.OnRay K φ z.val C
  pieces : ∃ (S : Finset M.X) (a : M.X → ℂ), (∀ h ∈ S, φ h ≠ 0) ∧
    φ = ∑ h ∈ S, a h • Jacquet.DeepLevel.coset M.haar (P.level K) compactLevi h ∧
    f = ∑ h ∈ S, a h • (((P.chart.root (z.val * h) : ℂ)⁻¹) •
      Jacquet.DeepLevel.coset G.haar K compact (P.chart.i (z.val * h)))

/-- Only restrictions of ambient rows enter the matching condition on the Levi. -/
def restrictions (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F]
    {G : LocalGroup.{g}} {H : LocalGroup.{r}} {M : LocalGroup.{b}} {N : LocalGroup.{d}}
    {θ : MulAut G.X} {τ : MulAut M.X} (P : Descent G θ M τ) (Q : Descent H 1 N 1)
    (rows : Set (Row G H θ)) : Set (Row M N τ) :=
  {U | ∃ R ∈ rows, U.Restricts F P Q R}

end MixedSourceDescent
open MixedSourceDescent

/-- Constant terms descend on restrictions, and the sum of incident chamber
lifts with their character corrections matches the twisted lift. -/
def MixedSourceDescentStatement : Prop :=
  Bifactor.LeviBifactorStatement.{u,b,g} → CentralFamilyStatement.{u,g,r,b,d} →
  Descent.ChamberStatement.{g,b} → Descent.ChamberStatement.{r,d} →
  Descent.StrictOrbitStatement.{g,b} → Descent.StrictOrbitStatement.{r,d} →
  ∀ {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {G : LocalGroup.{g}} {H : LocalGroup.{r}} {M : LocalGroup.{b}}
    {θ : MulAut G.X} {τ : MulAut M.X} {I : Type v} [Fintype I] {N : I → LocalGroup.{d}}
    [NonarchimedeanGroup G.X] [NonarchimedeanGroup H.X] [NonarchimedeanGroup M.X]
    [∀ i, NonarchimedeanGroup (N i).X] [G.haar.IsMulRightInvariant] [H.haar.IsMulRightInvariant]
    [M.haar.IsMulRightInvariant] [∀ i, (N i).haar.IsMulRightInvariant]
    [SecondCountableTopology M.X] [∀ i, SecondCountableTopology (N i).X]
    (P : Descent G θ M τ) (Q : ∀ i, Descent H 1 (N i) 1) (rows : Set (Row G H θ)),
    Replete rows →
    (∀ f t, (∀ R ∈ rows, R.Matches f t) → ∀ i, ∀ U ∈ restrictions F P (Q i) rows,
      U.Matches (P.constant f) ((Q i).constant t)) ∧
    ∀ (φ : SchwartzBruhat M.X) (ψ : ∀ i, SchwartzBruhat (N i).X)
      (f : SchwartzBruhat G.X) (t : I → SchwartzBruhat H.X)
      (z : Subgroup.center M.X) (w : ∀ i, Subgroup.center (N i).X) (χ : I → ℂˣ)
      (C : Set M.X) (D : ∀ i, Set (N i).X),
      Expansion P z C φ f → (∀ i, Expansion (Q i) (w i) (D i) (ψ i) (t i)) →
      (∀ R ∈ rows, R.Incidence (P.chart.i '' C) (fun i => (Q i).chart.i '' D i)) →
      (∀ i, Deforms F P (Q i) rows C (D i) z (w i) (χ i)) →
      (∀ i, ∀ U ∈ restrictions F P (Q i) rows, U.Matches φ (ψ i)) →
      ∀ R ∈ rows, R.Matches f (∑ i, (χ i : ℂ) • t i)

#check MixedSourceDescentStatement
end Langlands.Endoscopy.CoTempered
