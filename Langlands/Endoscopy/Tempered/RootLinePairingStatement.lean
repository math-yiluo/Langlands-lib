import Langlands.GroupScheme.Reductive.SplitKillingForm

/-! # The two coefficients on a pair of geometric root lines -/

noncomputable section
namespace Langlands.Endoscopy.Tempered
open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme
open GroupScheme.Lie GroupScheme.SplitKillingForm
open scoped _root_.CategoryTheory.MonObj GroupScheme.Lie.FieldLie

universe u

/-- Invariant forms pair only opposite weights. On nonzero opposite root
vectors the bracket and the form have the same coefficient up to the
half squared length of the coroot. -/
def RootLinePairingStatement : Prop :=
  ∀ {K : Type u} [Field K] [CharZero K] {G : GroupScheme (Spec (CommRingCat.of K))}
    [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]
    {T : CommGroupScheme (Spec (CommRingCat.of K))} (i : T.toGrp ⟶ G),
    IsConnectedReductive G → IsSplitTorus T.toGrp → IsMaximalTorus i →
    ∀ {J : Type u} (P : RootDatum J (characterLattice T) (cocharacterLattice T)),
    IsRootDatumOf i P →
    let V := Additive (lieKernel G K)
    ∀ β : LinearMap.BilinForm K V, (∀ z x y, β ⁅z, x⁆ y = β z ⁅x, y⁆) →
      (∀ α δ : characterLattice T, δ ≠ -α →
        ∀ x ∈ weightSpace i α, ∀ y ∈ weightSpace i δ, β x y = 0) ∧
      ∀ j : J, let H := corootVector i (P.coroot j)
        ∀ x ∈ weightSpace i (P.root j), x ≠ 0 →
        ∀ y ∈ weightSpace i (-P.root j), y ≠ 0 →
          H ≠ 0 ∧ ∃ c : Kˣ, ⁅x, y⁆ = (c : K) • H ∧ β x y = (c : K) * (β H H / 2)

end Langlands.Endoscopy.Tempered
