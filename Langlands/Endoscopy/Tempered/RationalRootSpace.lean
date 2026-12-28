import Langlands.Endoscopy.Tempered.BracketRootForm
import Langlands.Endoscopy.TransferFactor.Toral

/-! # Rational subspaces spanning geometric root lines -/

noncomputable section
namespace Langlands.Endoscopy.Tempered
open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme TransferFactor
open GroupScheme.Lie GroupScheme.SplitKillingForm
open scoped _root_.CategoryTheory.MonObj GroupScheme.Lie.FieldLie

universe u
set_option maxHeartbeats 1500000
set_option maxRecDepth 6000
set_option synthInstance.maxHeartbeats 200000

/-- A rational space in the geometric Lie algebra, with a common character
lattice for comparing the roots of different groups. The form is given on
the geometric Lie algebra and the image spans the indicated root spaces. -/
structure RationalRootSpace {F K X : Type u} [Field F] [Field K] [CharZero K] [Algebra F K]
    [AddCommGroup X] (ρ : Representation ℤ (K ≃ₐ[F] K) X) (R : Finset X)
    (W : Type u) [AddCommGroup W] [Module F W] where
  G : GroupScheme (Spec (CommRingCat.of K))
  [affine : IsAffineHom G.X.hom]
  [finiteType : LocallyOfFiniteType G.X.hom]
  T : CommGroupScheme (Spec (CommRingCat.of K))
  i : T.toGrp ⟶ G
  reductive : IsConnectedReductive G
  split : IsSplitTorus T.toGrp
  maximal : IsMaximalTorus i
  J : Type u
  D : RootDatum J (characterLattice T) (cocharacterLattice T)
  datum : IsRootDatumOf i D
  e : X ≃+ characterLattice T
  action : Representation ℤ (K ≃ₐ[F] K) (characterLattice T)
  intertwine : ∀ σ α, e (ρ σ α) = action σ (e α)
  root : ∀ α ∈ R, ∃ j, D.root j = e α
  β : LinearMap.BilinForm K (Additive (lieKernel G K))
  invariant : ∀ z x y, β ⁅z, x⁆ y = β z ⁅x, y⁆
  symmetric : ∀ x y, β x y = β y x
  separating : β.SeparatingLeft
  τ : (K ≃ₐ[F] K) → Additive (lieKernel G K) ≃+ Additive (lieKernel G K)
  bracket : ∀ σ x y, τ σ ⁅x, y⁆ = ⁅τ σ x, τ σ y⁆
  pairing : ∀ σ x y, β (τ σ x) (τ σ y) = σ (β x y)
  weights : ∀ σ α, α ∈ R → ∀ x ∈ weightSpace i (e α), τ σ x ∈ weightSpace i (e (ρ σ α))
  emb : let V := Additive (lieKernel G K)
        letI : Module F V := Module.compHom V (algebraMap F K)
        W →ₗ[F] V
  injective : Function.Injective emb
  fixed : ∀ σ w, τ σ (emb w) = emb w
  span : Submodule.span K (Set.range emb) = ⨆ α : R.map e.toEmbedding, weightSpace i α

namespace RationalRootSpace
attribute [instance] affine finiteType

variable {F K X W : Type u} [Field F] [Field K] [CharZero K] [Algebra F K]
    [AddCommGroup X] {ρ : Representation ℤ (K ≃ₐ[F] K) X} {R : Finset X}
    [AddCommGroup W] [Module F W] (M : RationalRootSpace ρ R W)

/-- Comparison with the bracket form on the designated root spaces. -/
def Canonical (Q : QuadraticForm F W) : Prop :=
  IsBracketRootForm M.i M.D (R.map M.e.toEmbedding) M.emb Q

/-- The restriction of half the diagonal of the geometric form. -/
def Restriction (q : QuadraticForm F W) : Prop :=
  ∀ w, 2 * algebraMap F K (q w) = M.β (M.emb w) (M.emb w)

/-- The values on the common lattice measured on actual coroots. -/
def Lengths (b : X → Kˣ) : Prop :=
  ∀ α ∈ R, ∀ j, M.D.root j = M.e α →
    let H := corootVector M.i (M.D.coroot j)
    (b α : K) = M.β H H / 2

end RationalRootSpace
end Langlands.Endoscopy.Tempered
