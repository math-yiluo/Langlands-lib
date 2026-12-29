import Langlands.Endoscopy.CoTempered.FlatStageLine
import Langlands.Endoscopy.GenericIntertwining.ProductLevi

/-! # Flat sections in the two product comparisons -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open GenericIntertwining GenericIntertwining.Refinement
open scoped TensorProduct
universe u v u₁ u₂ w₁ w₂

set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency.types false

/-- A flat extension and separate operator tests on one factor of the Levi. -/
def FactorFlatTests {F : Type u} [Group F] [TopologicalSpace F] [NonarchimedeanGroup F]
    {P P' : Subgroup F} {W : Type v} [AddCommGroup W] [Module ℂ W]
    (σ : ℂ → Representation ℂ P W) (σ' : ℂ → Representation ℂ P' W)
    (J : ∀ z, Induction.SmoothFunctions P (σ z) →ₗ[ℂ] Induction.SmoothFunctions P' (σ' z))
    (K : Subgroup F) (Ω : Set ℂ) : Prop :=
  ∀ f₀ : Induction.SmoothFunctions P (σ 0),
    ∃ f : ∀ z, Induction.SmoothFunctions P (σ z), f 0 = f₀ ∧
      (∀ z k, k ∈ K → Induction.eval P (σ z) (f z) k = Induction.eval P (σ 0) (f 0) k) ∧
      ∀ (h : F) (ℓ : Module.Dual ℂ W),
        let b := fun z => ℓ (Induction.eval P' (σ' z) (J z (f z)) h)
        MeromorphicOn b Ω ∧ ContinuousAt b 0

/-- Regularity for `ProductLevi.FirstLine` and `ProductLevi.SecondLine` from
the same tests on the inner Levi and separate tests on the moving factor. -/
def FlatProductLineStatement : Prop :=
  ∀ {G : Type u} [Group G] [TopologicalSpace G] [LocallyCompactSpace G]
    [NonarchimedeanGroup G] {Q L U : Subgroup G} {D : OuterParabolic Q L U}
    {V : Type v} [AddCommGroup V] [Module ℂ V] (S T : Refinement D)
    (e : T.M ≃ₜ* S.M) (π : ℂ → Representation ℂ S.M V) (hπ : ∀ z, IsSmooth (π z))
    (J : ∀ z, (S.inside (family S π hπ z)).representation.IntertwiningMap
      (T.inside (SmoothRep.pullback e (family S π hπ z))).representation)
    (H : Subgroup L) (Ω : Set ℂ)
    {H₁ : Type u₁} {H₂ : Type u₂} [Group H₁] [Group H₂]
    [TopologicalSpace H₁] [TopologicalSpace H₂] [LocallyCompactSpace H₁] [LocallyCompactSpace H₂]
    [NonarchimedeanGroup H₁] [NonarchimedeanGroup H₂] (θ : L ≃ₜ* H₁ × H₂)
    {P₁ : Subgroup H₁} {P₂ : Subgroup H₂}
    [CompactSpace (Induction.LeftQuotient P₁)] [CompactSpace (Induction.LeftQuotient P₂)]
    {W₁ : Type w₁} {W₂ : Type w₂} [AddCommGroup W₁] [Module ℂ W₁]
    [AddCommGroup W₂] [Module ℂ W₂], InnerFlatTests S T e π hπ J H Ω →
    (∀ (K₁ : Subgroup H₁) {P₁' : Subgroup H₁}
      (σ₁ : ℂ → Representation ℂ P₁ W₁) (σ₁' : ℂ → Representation ℂ P₁' W₁)
      (σ₂ : Representation ℂ P₂ W₂)
      (X : ∀ z, ProductLevi S (family S π hπ z) θ (σ₁ z) σ₂)
      (J₁ : ∀ z, Induction.SmoothFunctions P₁ (σ₁ z) →ₗ[ℂ] Induction.SmoothFunctions P₁' (σ₁' z)),
      (∀ l ∈ H, (θ l).1 ∈ K₁) →
      (∀ z t, ((X z).carrier.symm t : V) = (X 0).carrier.symm t) →
      FactorFlatTests σ₁ σ₁' J₁ K₁ Ω →
      ∀ (f₀ : Induction.SmoothFunctions P₁ (σ₁ 0)) (g : Induction.SmoothFunctions P₂ σ₂),
        ∃ f : ∀ z, Induction.SmoothFunctions P₁ (σ₁ z), f 0 = f₀ ∧
          ∀ (l : L) (ℓ : Module.Dual ℂ V) (h : H₁) (ℓ₁ : Module.Dual ℂ W₁),
            let a := fun z => ℓ ((J z ((X z).equiv (f z ⊗ₜ[ℂ] g))).1.1 l)
            let b := fun z => ℓ₁ (Induction.eval P₁' (σ₁' z) (J₁ z (f z)) h)
            MeromorphicOn a Ω ∧ MeromorphicOn b Ω ∧ ContinuousAt a 0 ∧ ContinuousAt b 0) ∧
    (∀ (K₂ : Subgroup H₂) {P₂' : Subgroup H₂}
      (σ₁ : Representation ℂ P₁ W₁)
      (σ₂ : ℂ → Representation ℂ P₂ W₂) (σ₂' : ℂ → Representation ℂ P₂' W₂)
      (X : ∀ z, ProductLevi S (family S π hπ z) θ σ₁ (σ₂ z))
      (J₂ : ∀ z, Induction.SmoothFunctions P₂ (σ₂ z) →ₗ[ℂ] Induction.SmoothFunctions P₂' (σ₂' z)),
      (∀ l ∈ H, (θ l).2 ∈ K₂) →
      (∀ z t, ((X z).carrier.symm t : V) = (X 0).carrier.symm t) →
      FactorFlatTests σ₂ σ₂' J₂ K₂ Ω →
      ∀ (f : Induction.SmoothFunctions P₁ σ₁) (g₀ : Induction.SmoothFunctions P₂ (σ₂ 0)),
        ∃ g : ∀ z, Induction.SmoothFunctions P₂ (σ₂ z), g 0 = g₀ ∧
          ∀ (l : L) (ℓ : Module.Dual ℂ V) (h : H₂) (ℓ₂ : Module.Dual ℂ W₂),
            let a := fun z => ℓ ((J z ((X z).equiv (f ⊗ₜ[ℂ] g z))).1.1 l)
            let b := fun z => ℓ₂ (Induction.eval P₂' (σ₂' z) (J₂ z (g z)) h)
            MeromorphicOn a Ω ∧ MeromorphicOn b Ω ∧ ContinuousAt a 0 ∧ ContinuousAt b 0)

end Langlands.Endoscopy.CoTempered
