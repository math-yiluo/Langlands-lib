import Langlands.Endoscopy.Weighted.InducedPlaceWeight

/-! # Normalized first moment at a transverse pair of roots -/

namespace Langlands.Endoscopy.Weighted
open Nonstandard RationalLie LocalField
open scoped ValuativeRel

universe u v a b c w

/-- For a simple transverse pair with integral regular reduction in the
base Levi, the first moment per unit of projected coroot length is the
unweighted mass times the proportion of nonzero residue classes. -/
def TransverseMomentStatement {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {Γ : Type v} [Group Γ] [Finite Γ]
    (π : UnramifiedQuotient F Γ) (p : ℕ) [Fact p.Prime] [CharP F p] : Prop :=
  ∀ {D : BasedDatum.{a,b,c}} {ρ : Γ →* D.datum.Aut} {S : Set D.I}
    {V : Type w} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {e : V ≃ₗ[ℝ] RealCocharacters D} {C : LocalLevi π ρ S} (U : LocalLieFamily C e),
    (¬ p ∣ Nat.card D.datum.weylGroup) → (¬ p ∣ Nat.card Γ) → InvariantFrame ρ e →
    ∀ (h : U.Normalized) (b : RegularParameter π ρ S) (Z : ToralPoint D (SeparableClosure F)),
    toralOrbit S Z = b.val → b.Integral →
    (∀ j ∈ S, algebraicExtensionAddValuation F (SeparableClosure F) (Z (D.datum.root j)) = 0) →
    ∀ i, ToralPoint.Transverse F Z S i → ∀ x : F,
    algebraMap F (SeparableClosure F) x = Z (D.datum.root i) → FML.ord F x = 1 →
    ∀ χ : LeviClasses (U.y b) → ℂ, U.rootMoment h.integral.pinning b χ i =
      ((1 - (residueCardinality F : ℝ)⁻¹ : ℝ) : ℂ) * (U.localBlock b χ).mass

end Langlands.Endoscopy.Weighted
