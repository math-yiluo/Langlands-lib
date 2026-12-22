import Langlands.Endoscopy.Weighted.RankUniformTransfer
import Langlands.Endoscopy.Weighted.LaurentInputs

/-! # The paired Lie identity at the full Levi pair across local fields -/

noncomputable section
namespace Langlands.Endoscopy.Nonstandard

open Weighted

attribute [local instance] LocalField.Laurent.valuativeRel

/-- The paired identity at the full Levi pair, with coefficient one, for all
corresponding regular parameters whose centralizer measures are paired. -/
def FullLeviIdentity {A B : BasedDatum} {ψ : Isogeny A B} {Γ : Type*} [Group Γ] [Finite Γ]
    {ρ : CommonAction ψ Γ} (M : LeviPair ρ)
    {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {π : UnramifiedQuotient F Γ} {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] {e : V ≃ₗ[ℝ] RealCocharacters A}
    (U : StableLieFamily M.levi₁ π e) (W : StableLieFamily M.levi₂ π (e.trans (realPush ψ))) :
    Prop :=
  ∀ b c, PairedAt M U W b c → U.stable b = W.stable c

/-- Halleck-Dubé's Theorem 17.9 at the given Levi pair, for every unramified
quotient and every pair of families over the Laurent series field of `k`. -/
def LaurentPairedInput {A B : BasedDatum.{0,0,0}} {ψ : Isogeny A B} {Γ : Type} [Group Γ]
    [Finite Γ] {ρ : CommonAction ψ Γ} (M : LeviPair ρ) (k : Type) [Field k] [Finite k] : Prop :=
  ∀ (π : UnramifiedQuotient (LaurentSeries k) Γ) {V : Type} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {e : V ≃ₗ[ℝ] RealCocharacters A}
    (X : StableLieFamily M.levi₁ π e) (Y : StableLieFamily M.levi₂ π (e.trans (realPush ψ)))
    (p : ℕ) [Fact p.Prime] [CharP (LaurentSeries k) p], PairedLocalIdentity M X Y p

/-- The field comparison at the full Levi pair. The Laurent identity at the
same pair, over the Laurent series field of a finite field `k` with as many
elements as the residue field of `F`, gives the identity over `F` for every
pair of unramified families with an invariant frame. Only the ranks enter the
bound on the residue characteristic, and the lattice condition at that prime
is kept. -/
def FullLeviTransferStatement : Prop :=
  ∀ (N : ℕ) {A B : BasedDatum.{0,0,0}} {ψ : Isogeny A B} {Γ : Type} [Group Γ] [Finite Γ]
    {ρ : CommonAction ψ Γ} (M : LeviPair ρ) (k : Type) [Field k] [Finite k]
    {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    (π : UnramifiedQuotient F Γ),
    M.first = Set.univ → M.second = Set.univ →
    LocalField.residueCardinality F = Nat.card k →
    Module.finrank ℤ A.X ≤ N → Module.finrank ℤ B.X ≤ N →
    2 < ringChar k → WaldspurgerGood N (ringChar k) → ψ.LatticeCompatible (ringChar k) →
    WeightedFacetIndependenceStatement.{0,0,0,0,0,0,0,0} →
    LaurentPairedInput M k →
    ∀ {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
      {e : V ≃ₗ[ℝ] RealCocharacters A}
      (U : StableLieFamily M.levi₁ π e) (W : StableLieFamily M.levi₂ π (e.trans (realPush ψ))),
      U.Unramified → W.Unramified → InvariantFrame ρ.first e → FullLeviIdentity M U W

end Langlands.Endoscopy.Nonstandard
