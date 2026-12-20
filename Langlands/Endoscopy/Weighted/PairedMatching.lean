import Langlands.Endoscopy.Weighted.PairedLabellingExistence
import Langlands.Endoscopy.Weighted.MatchingParameters
import Langlands.Endoscopy.Weighted.GoodPrimeProof

/-! # Simultaneous matching at a fixed residue cardinality -/

noncomputable section
namespace Langlands.Endoscopy.Weighted

open Nonstandard Langlands.Ngo.Nonstandard

universe u v w s

/-- A uniform bound for the prime tests and both integral toral maps. -/
def pairedPrimeBound {A B : BasedDatum} (ψ : Isogeny A B) : ℕ :=
  max (eventualBound (max (Module.finrank ℤ A.X) (Module.finrank ℤ B.X))) (parameterModulus ψ)

/-- The matching relation is total in both directions and carries the graph of
one regular parameter map to that of the other, preserving integrality. -/
def PairedMatching {A B : BasedDatum} {ψ : Isogeny A B}
    {Γ : Type w} [Group Γ] [Finite Γ] {ρ : CommonAction ψ Γ} (M : LeviPair ρ)
    {k : Type v} [Field k] [Finite k] {π₀ : Gal(AlgebraicClosure k/k) →* Γ}
    {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {L : Type s} [Field L] [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
    {π : UnramifiedQuotient F Γ} {π' : UnramifiedQuotient L Γ}
    (P : LabelField π₀ π) (Q : LabelField π₀ π')
    (j : RegularParameter π ρ.first M.first ≃ RegularParameter π ρ.second M.second)
    (j' : RegularParameter π' ρ.first M.first ≃ RegularParameter π' ρ.second M.second) : Prop :=
  (∀ b, b.Integral ↔ (j b).Integral) ∧ (∀ c, c.Integral ↔ (j' c).Integral) ∧
  (∀ b c, RegularParameter.Matches P Q b c ↔ RegularParameter.Matches P Q (j b) (j' c)) ∧
  (∀ b c, RegularParameter.Matches P Q b c → ((j b).Integral ↔ (j' c).Integral)) ∧
  (∀ b, ∃ c, RegularParameter.Matches P Q b c ∧ RegularParameter.Matches P Q (j b) (j' c)) ∧
  ∀ c, ∃ b, RegularParameter.Matches P Q b c ∧ RegularParameter.Matches P Q (j b) (j' c)

/-- The quotient can be transported to any field of the same residue cardinality.
Every pair of compatible label fields then gives the simultaneous matching. -/
def PairedMatchingStatement {A B : BasedDatum} {ψ : Isogeny A B}
    {Γ : Type w} [Group Γ] [Finite Γ] {ρ : CommonAction ψ Γ} (M : LeviPair ρ)
    (k : Type v) [Field k] [Finite k] {F : Type u} [Field F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F] (π : UnramifiedQuotient F Γ)
    (L : Type s) [Field L] [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L] : Prop :=
  LocalField.residueCardinality F = Nat.card k → LocalField.residueCardinality L = Nat.card k →
  pairedPrimeBound ψ < ringChar k →
    (∃ (π₀ : Gal(AlgebraicClosure k/k) →* Γ) (π' : UnramifiedQuotient L Γ),
      Function.Surjective π₀ ∧ IsOpen (π₀.ker : Set Gal(AlgebraicClosure k/k)) ∧
      Nonempty (LabelField π₀ π) ∧ Nonempty (LabelField π₀ π')) ∧
    ∀ {π₀ : Gal(AlgebraicClosure k/k) →* Γ} {π' : UnramifiedQuotient L Γ}
      (P : LabelField π₀ π) (Q : LabelField π₀ π'),
      GoodPrime ψ (ringChar (LocalField.ResidueField F)) ∧
      GoodPrime ψ (ringChar (LocalField.ResidueField L)) ∧
      ParameterUnits ψ (SeparableClosure F) ∧ ParameterUnits ψ (SeparableClosure L) ∧
      ∀ (h : ToralUnits ψ (SeparableClosure F)) (h' : ToralUnits ψ (SeparableClosure L)),
        (∃! j, MapsRegularParameters M π h j) ∧ (∃! j', MapsRegularParameters M π' h' j') ∧
        ∀ j j', MapsRegularParameters M π h j → MapsRegularParameters M π' h' j' →
          PairedMatching M P Q j j'

end Langlands.Endoscopy.Weighted
