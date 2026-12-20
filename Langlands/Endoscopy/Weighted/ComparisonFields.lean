import Langlands.Endoscopy.Weighted.MatchingParameters
import Langlands.Endoscopy.Weighted.TameFrameExistenceProof
import Langlands.Endoscopy.Weighted.TameGradingProof
import Langlands.Endoscopy.Weighted.TameQuotientProof
import Langlands.Endoscopy.Weighted.RegularLabellingProof
import Langlands.LocalField.LaurentSeries

/-! # Transport of the unramified quotient to a field of the same residue cardinality -/

noncomputable section
namespace Langlands.Endoscopy.Weighted

open Nonstandard

variable {Γ : Type*} [Group Γ] [Finite Γ]
  {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {k : Type*} [Field k] [Finite k]
  {L : Type*} [Field L] [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]

/-- The first quotient is given. The second one is transported through a
common residue Galois quotient, with tame frames and gradings on both sides. -/
structure ComparisonFields (k : Type*) [Field k] [Finite k] (π : UnramifiedQuotient F Γ)
    (L : Type*) [Field L] [ValuativeRel L] [TopologicalSpace L]
    [IsNonarchimedeanLocalField L] where
  residue : Gal(AlgebraicClosure k/k) →* Γ
  other : UnramifiedQuotient L Γ
  first : LabelField residue π
  second : LabelField residue other

namespace ComparisonFields

variable {π : UnramifiedQuotient F Γ}

theorem nonempty_iff : Nonempty (ComparisonFields k π L) ↔
    LocalField.residueCardinality F = Nat.card k ∧ LocalField.residueCardinality L = Nat.card k := by
  constructor
  · rintro ⟨R⟩
    exact ⟨R.first.frame.card, R.second.frame.card⟩
  rintro ⟨h, h'⟩
  obtain ⟨A⟩ := nonempty_fieldFrame_iff.mpr h
  obtain ⟨A'⟩ := nonempty_fieldFrame_iff.mpr h'
  obtain ⟨B⟩ := tameFrameExistence A
  obtain ⟨B'⟩ := tameFrameExistence A'
  obtain ⟨P⟩ := tameGrading B
  obtain ⟨Q⟩ := tameGrading B'
  obtain ⟨π₀, ⟨hs, ho, hm⟩, -⟩ := (tameQuotient B).1 π.proj π.surj π.open_ker π.inertia
  obtain ⟨p, ⟨hs', ho', hi', hm'⟩, -⟩ := (tameQuotient B').2 π₀ hs ho
  exact ⟨⟨π₀, ⟨p, hs', ho', hi'⟩, ⟨A, B, P, hm⟩, ⟨A', B', Q, hm'⟩⟩⟩

/-- A comparison with a prescribed second field, using the actual residue
field of the first one as coefficient field. -/
def ofCardEq (π : UnramifiedQuotient F Γ)
    (h : LocalField.residueCardinality L = LocalField.residueCardinality F) :
    ComparisonFields (LocalField.ResidueField F) π L :=
  Classical.choice (nonempty_iff.mpr ⟨rfl, h⟩)

attribute [local instance] LocalField.Laurent.valuativeRel

/-- Positive-characteristic counterpart of the given local field and quotient. -/
def laurent (π : UnramifiedQuotient F Γ) :
    ComparisonFields (LocalField.ResidueField F) π (LaurentSeries (LocalField.ResidueField F)) :=
  ofCardEq π (LocalField.Laurent.residueCardinality_eq (LocalField.ResidueField F))

theorem laurent_char (k : Type*) [Field k] [Finite k] :
    ringChar (LaurentSeries k) = ringChar k ∧ (ringChar k).Prime :=
  ⟨(Algebra.ringChar_eq k (LaurentSeries k)).symm, CharP.char_is_prime k (ringChar k)⟩

theorem exists_match (R : ComparisonFields k π L) {D : BasedDatum} {ρ : Γ →* D.datum.Aut}
    {S : Set D.I} {N : ℕ} (hg : WaldspurgerGood N (ringChar k))
    (hr : Module.finrank ℤ D.X ≤ N) (b : RegularParameter π ρ S) :
    ∃ c : RegularParameter R.other ρ S, b.Matches R.first R.second c ∧
      (c.Integral ↔ b.Integral) :=
  LabelField.exists_match hg hr (regularLabelling R.first.grading π R.residue ρ S)
    (regularLabelling R.second.grading R.other R.residue ρ S) b

end ComparisonFields
end Langlands.Endoscopy.Weighted
