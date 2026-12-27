import Langlands.GroupScheme.Reductive.SplitKillingForm
import Langlands.Endoscopy.TransferFactor.Toral

/-! # Root coordinates from the invariant pairing -/

noncomputable section
namespace Langlands.Endoscopy.Tempered
open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme TransferFactor
open GroupScheme.Lie GroupScheme.SplitKillingForm
open scoped _root_.CategoryTheory.MonObj GroupScheme.Lie.FieldLie

universe u
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000
set_option synthInstance.maxHeartbeats 200000

/-- On a rational space in the span of equivariant root vectors, construct
separating equivariant coordinates and the common bracket coefficients for
the two root forms. -/
def RootLineExpansionStatement : Prop :=
  ∀ {F K : Type u} [Field F] [Field K] [CharZero K] [Algebra F K]
    {G : GroupScheme (Spec (CommRingCat.of K))} [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]
    {T : CommGroupScheme (Spec (CommRingCat.of K))} (i : T.toGrp ⟶ G),
    IsConnectedReductive G → IsSplitTorus T.toGrp → IsMaximalTorus i →
    ∀ {J : Type u} (D : RootDatum J (characterLattice T) (cocharacterLattice T)),
    IsRootDatumOf i D →
    let V := Additive (lieKernel G K)
    letI : Module F V := Module.compHom V (algebraMap F K)
    ∀ (ρ : Representation ℤ (K ≃ₐ[F] K) (characterLattice T)) (R : Finset (characterLattice T)),
      IsGaloisRootSet ρ R → (∀ α ∈ R, ∃ j, D.root j = α) →
      ∀ β : LinearMap.BilinForm K V, (∀ z x y, β ⁅z, x⁆ y = β z ⁅x, y⁆) →
      (∀ x y, β x y = β y x) →
      ∀ (b : characterLattice T → Kˣ) (E : characterLattice T → V),
      (∀ j, D.root j ∈ R → let H := corootVector i (D.coroot j)
        (b (D.root j) : K) = β H H / 2) →
      (∀ α ∈ R, b (-α) = b α) →
      (∀ α ∈ R, ∀ σ : K ≃ₐ[F] K, (b (ρ σ α) : K) = σ (b α : K)) →
      (∀ α ∈ R, E α ∈ weightSpace i α ∧ E α ≠ 0) →
      ∀ τ : (K ≃ₐ[F] K) → V → V, (∀ σ x y, β (τ σ x) (τ σ y) = σ (β x y)) →
      (∀ α ∈ R, ∀ σ, E (ρ σ α) = τ σ (E α)) →
      ∀ {W : Type u} [AddCommGroup W] [Module F W] (emb : W →ₗ[F] V), Function.Injective emb →
      (∀ σ w, τ σ (emb w) = emb w) → (∀ w, emb w ∈ Submodule.span K (E '' (R : Set _))) →
      ∃ (c : characterLattice T → Kˣ) (P : characterLattice T → W →ₗ[F] K),
        (∀ α ∈ R, c (-α) = c α) ∧
        (∀ α ∈ R, ∀ σ : K ≃ₐ[F] K, (c (ρ σ α) : K) = σ (c α : K)) ∧
        (∀ α ∈ R, ∀ (σ : K ≃ₐ[F] K) w, P (ρ σ α) w = σ (P α w)) ∧
        (∀ w, (∀ α ∈ R, P α w = 0) → w = 0) ∧
        (∀ w, emb w = ∑ α ∈ R, P α w • E α) ∧
        (∀ j, D.root j ∈ R → ⁅E (D.root j), E (-D.root j)⁆ =
          (c (D.root j) : K) • corootVector i (D.coroot j)) ∧
        ∀ w v, β (emb w) (emb v) = ∑ α ∈ R, ((c α : K) * (b α : K)) * (P α w * P (-α) v)

end Langlands.Endoscopy.Tempered
