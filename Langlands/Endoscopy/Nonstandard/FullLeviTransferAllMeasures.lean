import Langlands.Endoscopy.Nonstandard.FullLeviTransferByDiagram

/-! # Transfer at the full Levi pair for all centralizer measures -/

noncomputable section
namespace Langlands.Endoscopy.Nonstandard.PrescribedDiagrams.AllMeasures

open Weighted

attribute [local instance] LocalField.Laurent.valuativeRel

/-- Halleck-Dubé's Theorem 17.9 at the given Levi pair over the Laurent series
field of `k`, for one pair of unramified families with prescribed induced
diagrams: for every unramified quotient, invariant frame and pair of diagrams,
when the characteristic `p` is good for the action and prime to the order of
`Γ`, some pair of unramified families with these diagrams satisfies the paired
identity for every choice of centralizer measures. -/
def LaurentPairedInput {A B : BasedDatum.{0,0,0}} {ψ : Isogeny A B} {Γ : Type} [Group Γ]
    [Finite Γ] {ρ : CommonAction ψ Γ} (M : LeviPair ρ) (k : Type) [Field k] [Finite k] : Prop :=
  ∀ (π : UnramifiedQuotient (LaurentSeries k) Γ) {V : Type} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {e : V ≃ₗ[ℝ] RealCocharacters A}
    (A₁ : InducedDiagram (RootInduction.trivial M.levi₁))
    (A₂ : InducedDiagram (RootInduction.trivial M.levi₂))
    (p : ℕ) [Fact p.Prime] [CharP (LaurentSeries k) p],
    ρ.GoodAt p → ¬ p ∣ Nat.card Γ → InvariantFrame ρ.first e →
    ∃ (X : StableLieFamily M.levi₁ π e) (Y : StableLieFamily M.levi₂ π (e.trans (realPush ψ))),
      X.A = A₁ ∧ Y.A = A₂ ∧ X.Unramified ∧ Y.Unramified ∧
      ∀ (mx : X.MeasureSystem) (ny : Y.MeasureSystem),
        PairedLocalIdentity M (X.withMeasures mx) (Y.withMeasures ny) p

/-- The field comparison at the full Levi pair. The Laurent identity at the
same pair, over the Laurent series field of a finite field `k` with as many
elements as the residue field of `F`, gives the identity over `F` for every
pair of unramified families with an invariant frame. Only the ranks enter the
bound on the residue characteristic; the lattice condition at that prime and
the condition that it does not divide the order of `Γ` are kept. -/
def FullLeviTransferStatement : Prop :=
  ∀ (N : ℕ) {A B : BasedDatum.{0,0,0}} {ψ : Isogeny A B} {Γ : Type} [Group Γ] [Finite Γ]
    {ρ : CommonAction ψ Γ} (M : LeviPair ρ) (k : Type) [Field k] [Finite k]
    {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    (π : UnramifiedQuotient F Γ),
    M.first = Set.univ → M.second = Set.univ →
    LocalField.residueCardinality F = Nat.card k →
    Module.finrank ℤ A.X ≤ N → Module.finrank ℤ B.X ≤ N →
    2 < ringChar k → WaldspurgerGood N (ringChar k) → ψ.LatticeCompatible (ringChar k) →
    ¬ ringChar k ∣ Nat.card Γ →
    WeightedFacetIndependenceStatement.{0,0,0,0,0,0,0,0} →
    PrescribedDiagrams.AllMeasures.LaurentPairedInput M k →
    ∀ {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
      {e : V ≃ₗ[ℝ] RealCocharacters A}
      (U : StableLieFamily M.levi₁ π e) (W : StableLieFamily M.levi₂ π (e.trans (realPush ψ))),
      U.Unramified → W.Unramified → InvariantFrame ρ.first e → FullLeviIdentity M U W

end Langlands.Endoscopy.Nonstandard.PrescribedDiagrams.AllMeasures
