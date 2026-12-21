import Langlands.Stabilization.Local.Weighted.RootScaling
import Langlands.Endoscopy.TwistedSpace

/-! # Systems of functions on the roots of semisimple centralizers -/

open Langlands.Endoscopy

namespace Langlands.Stabilization.Local.Weighted

variable {G X : Type*} [Group G] {Ω : Type*} [Field Ω]
  {Γ : Type*} [Group Γ] {D : TwistedSpace G X} {S : Set X} {E : S → Type*}

/-- Geometric point groups and character coordinates for the connected
centralizers of the rational semisimple elements `S`. -/
structure CentralizerRootData (D : TwistedSpace G X) (S : Set X)
    (Γ : Type*) (Ω : Type*) [Field Ω] (E : S → Type*) where
  C : S → Subgroup G
  centralizes : ∀ η, C η ≤ D.centralizer η.val
  torus : S → Subgroup G
  torus_le : ∀ η, torus η ≤ C η
  roots : ∀ η, Finset (E η)
  character : ∀ η, roots η → ↥(torus η) →* Ωˣ
  quasiSplit : ∀ η, Γ → E η → E η

variable (P : CentralizerRootData D S Γ Ω E)

/-- Transport of an absolute root through `Ad(x)`, allowing a change of
maximal torus by the connected centralizer of `η`. -/
def MatchesRoot (η η' : S) (x : G) (α : P.roots η) (α' : P.roots η') : Prop :=
  ∃ z ∈ P.C η,
    (P.torus η').map (MulAut.conj (z * x)).toMonoidHom = P.torus η ∧
    ∀ (t' : P.torus η') (t : P.torus η),
      MulAut.conj (z * x) t'.val = t.val → P.character η α t = P.character η' α' t'

/-- MW II.1.9(1)–(2), with `σ` the natural Galois action on `G`.
The twisted space uses right conjugation, so `D.conj x η = x⁻¹ η x`. -/
def IsSystemB [∀ η, NormedAddCommGroup (E η)] [∀ η, InnerProductSpace ℝ (E η)]
    (σ : Γ →* MulAut G) (B : ∀ η, E η → ℚ) : Prop :=
  (∀ η, IsRootFunctionB (P.roots η) (B η) (P.quasiSplit η)) ∧
  ∀ (η η' : S) (x : G), D.conj x η.val = η'.val →
    (∀ s, x * (σ s x)⁻¹ ∈ P.C η) →
    ∀ (α : P.roots η) (α' : P.roots η'),
      MatchesRoot P η η' x α α' → B η α.val = B η' α'.val

end Langlands.Stabilization.Local.Weighted

#check Langlands.Stabilization.Local.Weighted.IsSystemB
