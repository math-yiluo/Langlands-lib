import Langlands.Endoscopy.Weighted.BaseCountTransfer

/-! # The local count comparison for simple intersections -/

namespace Langlands.Endoscopy.Weighted
open Nonstandard CentralProjection RationalLie LocalField
open scoped ValuativeRel
universe t v' v a b c w

/-- The unweighted transfer and nonvanishing needed at the base of the
Levi interval. The two root orders are `n` and `n + 2 * r`, so the only
possible nontrivial multiplier in the count comparison is `q`. -/
def SimpleBaseTransferStatement {K : Type t} [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] {Δ : Type v'} [Group Δ] [Finite Δ]
    (δ : UnramifiedQuotient K Δ) (p : ℕ) [Fact p.Prime] [CharP K p] : Prop :=
  ∀ {Γ : Type v} [Group Γ] [Finite Γ] {D : BasedDatum.{a,b,c}}
    {ρ σ : Γ →* D.datum.Aut} {S M : Set D.I} (E : RootInduction ρ σ S M) (f : Δ →* Γ)
    {V : Type w} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {e : V ≃ₗ[ℝ] RealCocharacters D} {C : LocalLevi δ (σ.comp f) M} (U : LocalLieFamily C e),
    (¬ p ∣ Nat.card D.datum.weylGroup) → (¬ p ∣ Nat.card Γ) → (¬ p ∣ Nat.card Δ) →
    E.HasChamber → InvariantFrame σ e → ∀ (h : U.Normalized)
    {B : InducedDatum (ρ.comp f) (S := S) ⟨S, Set.Subset.rfl⟩} (Y : B.AtPlace δ e)
    (b : RegularParameter δ (ρ.comp f) S) (Z : ToralPoint D (SeparableClosure K)),
    toralOrbit S Z = b.val → b.Integral → ∀ n r : ℕ, n + r ≤ 1 →
    algebraicExtensionAddValuation K (SeparableClosure K) (Z.productOn S) = ((n : ℝ) : WithTop ℝ) →
    algebraicExtensionAddValuation K (SeparableClosure K) (Z.productOn M) =
      (((n + 2 * r : ℕ) : ℝ) : WithTop ℝ) → E.CountTransfer f U h Y b r

end Langlands.Endoscopy.Weighted
