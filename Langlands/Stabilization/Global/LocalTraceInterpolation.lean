import Langlands.Stabilization.Global.SupplementaryTraces
import Langlands.BaseChange.TwistedCharacter.Basic

/-! # Interpolation of essential lifted characters on symmetric tests -/

noncomputable section
set_option autoImplicit false
open MeasureTheory Langlands.HarmonicAnalysis
open Langlands.TraceFormula.Ordinary.WeightedCharacter

namespace Langlands.Stabilization.Global

universe i b w z y

/-- Representatives of essential lifts within one inducing block, without
repetition modulo conjugacy and the central action. -/
structure EssentialBlock where
  E : Type
  [group : Group E]
  [finite : Fintype E]
  Z : Subgroup E
  central : Z ≤ Subgroup.center E
  χ : Z →* ℂˣ
  selected : Finset E
  essential : ∀ r ∈ selected, RGroup.Essential Z χ r
  distinct : ∀ r ∈ selected, ∀ s ∈ selected, ∀ a : Z, IsConj r (a.val * s) → r = s

attribute [instance] EssentialBlock.group EssentialBlock.finite

abbrev EssentialBlock.Label (B : EssentialBlock) := RGroup.Label B.Z B.χ

/-- Disjoint constituent lists and the lifts entering each orbit average. -/
structure LocalTraceFamily (H : Type) [Group H] [TopologicalSpace H] (I : Type i) where
  B : Type b
  [blocks : Fintype B]
  block : B → EssentialBlock
  π : (Σ b, (block b).Label) → SmoothRep.{0,0,z} ℂ H
  adm : ∀ a, (π a).IsAdmissible
  irr : ∀ a, (π a).IsIrreducible
  disjoint : Pairwise fun a c => ¬ Nonempty ((π a).representation.Equiv (π c).representation)
  Ω : Type w
  [finite : Fintype Ω]
  [nonempty : Nonempty Ω]
  action : Ω → H ≃ₜ* H
  orbit : (Σ b, ↥(block b).selected) → I
  row : I → Ω → (Σ b, ↥(block b).selected)
  belongs : ∀ i ω, orbit (row i ω) = i

attribute [instance] LocalTraceFamily.blocks LocalTraceFamily.finite LocalTraceFamily.nonempty

namespace LocalTraceFamily

variable {H : Type} [Group H] [TopologicalSpace H] {I : Type i} (A : LocalTraceFamily H I)

def average (f : SchwartzBruhat H) : H → ℂ :=
  fun x => (Fintype.card A.Ω : ℂ)⁻¹ * ∑ ω, f (A.action ω x)

variable [IsTopologicalGroup H] [T2Space H] [LocallyCompactSpace H] [TotallyDisconnectedSpace H]

/-- Constituent expansion with the inverse lift in the character of the
multiplicity space, corresponding to the dual action. -/
def raw (M : HaarData H) (j : Σ b, ↥(A.block b).selected) (f : SchwartzBruhat H) : ℂ := by
  letI := M.measurable
  letI := M.borel
  letI := M.haar
  exact ∑ a : (A.block j.1).Label, RGroup.trace a j.2.val⁻¹ *
    Character.distribution M.vol (A.π ⟨j.1,a⟩).representation (A.adm ⟨j.1,a⟩) f

/-- Actual lifted traces of averaged tests are the normalized sums of their
conjugate constituent expansions. -/
def Realizes {M : HaarData H} {Q : Submodule ℂ (H → ℂ)} (T : I → LiftedTrace M Q) : Prop :=
  ∀ f : SchwartzBruhat H, ∃ h : A.average f ∈ Q, ∀ i,
    (T i).value ⟨A.average f, h⟩ = (Fintype.card A.Ω : ℂ)⁻¹ * ∑ ω, A.raw M (A.row i ω) f

end LocalTraceFamily

/-- Simultaneous interpolation on the selected essential lifts in one finite
cover and on the given orbit representatives at a nonarchimedean place. -/
def LocalTraceInterpolationStatement : Prop :=
  (∀ B : EssentialBlock, ∀ c : ↥B.selected → ℂ, ∃ d : B.Label → ℂ,
    ∀ r : ↥B.selected, ∑ a, RGroup.trace a r.val⁻¹ * d a = c r) ∧
  ∀ {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    [T2Space H] [LocallyCompactSpace H] [TotallyDisconnectedSpace H]
    {I : Type i} (A : LocalTraceFamily.{i,b,w,z} H I)
    {M : HaarData H} {Q : Submodule ℂ (H → ℂ)} (T : I → LiftedTrace.{y} M Q),
    A.Realizes T → ∀ c : I → ℂ, ∃ g : Q, ∀ i, (T i).value g = c i

end Langlands.Stabilization.Global
