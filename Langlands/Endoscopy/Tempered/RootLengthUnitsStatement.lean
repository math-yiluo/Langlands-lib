import Langlands.Endoscopy.Tempered.RootLinePairingStatement
import Langlands.Endoscopy.TransferFactor.Toral

/-! # Half squared coroot lengths as equivariant units -/

noncomputable section
namespace Langlands.Endoscopy.Tempered
open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme TransferFactor
open GroupScheme.Lie GroupScheme.SplitKillingForm
open scoped _root_.CategoryTheory.MonObj GroupScheme.Lie.FieldLie

universe u
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000
set_option synthInstance.maxHeartbeats 200000

/-- The scalars defined by normalized opposite root vectors can be
computed from the coroots. They are nonzero, even, and equivariant. -/
def RootLengthUnitsStatement : Prop :=
  ∀ {F K : Type u} [Field F] [Field K] [CharZero K] [Algebra F K]
    {G : GroupScheme (Spec (CommRingCat.of K))} [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]
    {T : CommGroupScheme (Spec (CommRingCat.of K))} (i : T.toGrp ⟶ G),
    IsConnectedReductive G → IsSplitTorus T.toGrp → IsMaximalTorus i →
    ∀ {J : Type u} (D : RootDatum J (characterLattice T) (cocharacterLattice T)),
    IsRootDatumOf i D →
    let V := Additive (lieKernel G K)
    ∀ (ρ : Representation ℤ (K ≃ₐ[F] K) (characterLattice T)) (R : Finset (characterLattice T)),
      IsGaloisRootSet ρ R → (∀ α ∈ R, ∃ j, D.root j = α) →
      ∀ β : LinearMap.BilinForm K V, (∀ z x y, β ⁅z, x⁆ y = β z ⁅x, y⁆) →
      (∀ x y, β x y = β y x) → β.SeparatingLeft →
      ∀ τ : (K ≃ₐ[F] K) → V ≃+ V, (∀ σ x y, τ σ ⁅x, y⁆ = ⁅τ σ x, τ σ y⁆) →
      (∀ σ x y, β (τ σ x) (τ σ y) = σ (β x y)) →
      (∀ σ α, α ∈ R → ∀ x ∈ weightSpace i α, τ σ x ∈ weightSpace i (ρ σ α)) →
      ∃ b : characterLattice T → Kˣ,
        (∀ j, D.root j ∈ R → let H := corootVector i (D.coroot j)
          (b (D.root j) : K) = β H H / 2) ∧
        (∀ α ∈ R, b (-α) = b α) ∧
        (∀ α ∈ R, ∀ σ : K ≃ₐ[F] K, (b (ρ σ α) : K) = σ (b α : K)) ∧
        ∀ j, D.root j ∈ R → ∀ x ∈ weightSpace i (D.root j), ∀ y ∈ weightSpace i (-D.root j),
          ⁅x, y⁆ = corootVector i (D.coroot j) → (b (D.root j) : K) = β x y

end Langlands.Endoscopy.Tempered
