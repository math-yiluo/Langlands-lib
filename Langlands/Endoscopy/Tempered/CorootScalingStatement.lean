import Langlands.GroupScheme.Reductive.SplitKillingForm
import Langlands.GroupScheme.Reductive.BasedRootDatumProjection

/-! # The full root scaling system of an invariant form -/

noncomputable section
namespace Langlands.Endoscopy.Tempered
open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme
open GroupScheme.Lie
open scoped _root_.CategoryTheory.MonObj GroupScheme.Lie.FieldLie

universe u
/-- The scalars of a normalized family of simple root pairs extend to all roots.
Their values, computed on coroots, are independent of the normalized vectors. -/
def CorootScalingStatement : Prop :=
  ∀ (K : Type u) [Field K] [CharZero K] (G : GroupScheme (Spec (CommRingCat.of K)))
    [IsAffineHom G.X.hom] (p : SplitPinning G),
    let V := Additive (lieKernel G K)
    let X := p.pinning.rootVector
    let H := fun i => cocharacterLieVector (CommGroupScheme.groupHom (p.rootDatum.coroot i) ≫
      p.inclusion)
    ∀ β : LinearMap.BilinForm K V, (∀ h x y, β ⁅h, x⁆ y = β h ⁅x, y⁆) →
    ∀ y : p.base.support → V,
      (∀ a : p.base.support, y a ∈ weightSpace p.inclusion (-p.rootDatum.root a)) →
      (∀ a : p.base.support, ⁅X a, y a⁆ = H a) → (∀ a, β (X a) (y a) ≠ 0) →
      ∃ b : p.rootIndex → Kˣ,
        (∀ a : p.base.support, (b a : K) = β (X a) (y a)) ∧
        (∀ i, (b i : K) = β (H i) (H i) / 2) ∧
        (∀ i, ∀ e ∈ weightSpace p.inclusion (p.rootDatum.root i),
          ∀ f ∈ weightSpace p.inclusion (-p.rootDatum.root i),
          ⁅e, f⁆ = H i → (b i : K) = β e f) ∧
        (∀ (w : p.rootDatum.weylGroup) i, b (w.val.indexEquiv i) = b i) ∧
        ∀ (θ : p.basedRootDatumAut) (σ : K ≃+* K),
          (∀ a d : p.base.support, θ.val.indexEquiv a = d → σ (β (X a) (y a)) = β (X d) (y d)) →
          ∀ i, (b (θ.val.indexEquiv i) : K) = σ (b i : K)

end Langlands.Endoscopy.Tempered
