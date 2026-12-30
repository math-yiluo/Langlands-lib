import Langlands.Endoscopy.CoTempered.FlatProductLine

/-! # The inner family supplied by one moving factor -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open MeasureTheory GenericIntertwining GenericIntertwining.Refinement Aubert.General
open scoped TensorProduct
universe u v u₁ u₂ w₁ w₂ m

set_option maxHeartbeats 3000000
set_option backward.isDefEq.respectTransparency.types false

/-- Transport the operator of a single product factor to the inner induction.
Compact tests and Weyl integral formulas descend separately. -/
def ProductInnerStatement : Prop :=
  ∀ {G : Type u} [Group G] [TopologicalSpace G] [LocallyCompactSpace G]
    [NonarchimedeanGroup G] {Q L U : Subgroup G} {D : OuterParabolic Q L U}
    {V : Type v} [AddCommGroup V] [Module ℂ V] (S T : Refinement D)
    (e : T.M ≃ₜ* S.M) (π : ℂ → Representation ℂ S.M V) (hπ : ∀ z, IsSmooth (π z))
    {H₁ : Type u₁} {H₂ : Type u₂} [Group H₁] [Group H₂]
    [TopologicalSpace H₁] [TopologicalSpace H₂] [LocallyCompactSpace H₁] [LocallyCompactSpace H₂]
    [NonarchimedeanGroup H₁] [NonarchimedeanGroup H₂] (θ : L ≃ₜ* H₁ × H₂)
    {P₁ : Subgroup H₁} {P₂ : Subgroup H₂}
    [CompactSpace (Induction.LeftQuotient P₁)] [CompactSpace (Induction.LeftQuotient P₂)]
    {W₁ : Type w₁} {W₂ : Type w₂} [AddCommGroup W₁] [Module ℂ W₁]
    [AddCommGroup W₂] [Module ℂ W₂],
    let := D.closedLevi.locallyCompactSpace
    (∀ {P₁' : Subgroup H₁} [CompactSpace (Induction.LeftQuotient P₁')]
      (σ₁ : ℂ → Representation ℂ P₁ W₁) (σ₁' : ℂ → Representation ℂ P₁' W₁)
      (σ₂ : Representation ℂ P₂ W₂)
      (X : ∀ z, ProductLevi S (family S π hπ z) θ (σ₁ z) σ₂)
      (Y : ∀ z, ProductLevi T (SmoothRep.pullback e (family S π hπ z)) θ (σ₁' z) σ₂)
      (J₁ : ∀ z, (Induction.smoothInduced P₁ (σ₁ z)).IntertwiningMap
        (Induction.smoothInduced P₁' (σ₁' z))),
      (∀ z t, ((X z).carrier.symm t : V) = (X 0).carrier.symm t ∧
        ((Y z).carrier.symm t : V) = (X 0).carrier.symm t) →
      ∃ J : ∀ z, (S.inside (family S π hπ z)).representation.IntertwiningMap
          (T.inside (SmoothRep.pullback e (family S π hπ z))).representation,
        (∀ z f g, J z ((X z).equiv (f ⊗ₜ[ℂ] g)) = (Y z).equiv (J₁ z f ⊗ₜ[ℂ] g)) ∧
        (∀ (H : Subgroup L) (K : Subgroup H₁) (Ω : Set ℂ),
          (∀ l : L, ∃ (p : S.innerParabolic.P) (k : H), l = p.val * k.val) →
          (∀ l ∈ H, (θ l).1 ∈ K) → FactorFlatTests σ₁ σ₁' (fun z => (J₁ z).toLinearMap) K Ω →
          InnerFlatTests S T e π hπ J H Ω) ∧
        ∀ (w : L) {M : Type m} [Group M] [TopologicalSpace M] (ρ : Representation ℂ M W₁)
          (ι : M →* S.M.subgroupOf L) (N N' : Subgroup H₁) (v : H₁)
          [MeasurableSpace (WeylQuotient N N' v)]
          [MeasurableSpace (WeylQuotient (S.N.subgroupOf L) (T.N.subgroupOf L) w)]
          (μ : Measure (WeylQuotient N N' v))
          (ν : Measure (WeylQuotient (S.N.subgroupOf L) (T.N.subgroupOf L) w))
          (κ : WeylQuotient N N' v ≃ᵐ WeylQuotient (S.N.subgroupOf L) (T.N.subgroupOf L) w)
          (z r : ℂ), Continuous ι →
          (∀ (x : M) (a : V), (X z).carrier (π z (subgroupOfContinuousEquiv S.levi_le (ι x)) a) =
            TensorProduct.map (ρ x) LinearMap.id ((X z).carrier a)) →
          θ w = (v, 1) → (∀ y : T.N.subgroupOf L, ∃ u : N', θ y = ((u : H₁), 1)) →
          MeasurePreserving κ μ ν →
          (∀ (y : T.N.subgroupOf L) (u : N'), θ y = ((u : H₁), 1) →
            κ (Quotient.mk _ u) = Quotient.mk _ y) →
          (∀ f : Induction.SmoothFunctions P₁ (σ₁ z),
            HasWeylIntegral ρ N N' v μ (Induction.eval P₁ (σ₁ z) f) 1
              (r • Induction.eval P₁' (σ₁' z) (J₁ z f) 1)) →
          ∀ φ : S.inside (family S π hπ z),
            HasWeylIntegral ((π z).comp (subgroupOfContinuousEquiv S.levi_le).toMonoidHom)
              (S.N.subgroupOf L) (T.N.subgroupOf L) w ν φ.1.1 1 (r • (J z φ).1.1 1)) ∧
    (∀ {P₂' : Subgroup H₂} [CompactSpace (Induction.LeftQuotient P₂')]
      (σ₂ : ℂ → Representation ℂ P₂ W₂) (σ₂' : ℂ → Representation ℂ P₂' W₂)
      (σ₁ : Representation ℂ P₁ W₁)
      (X : ∀ z, ProductLevi S (family S π hπ z) θ σ₁ (σ₂ z))
      (Y : ∀ z, ProductLevi T (SmoothRep.pullback e (family S π hπ z)) θ σ₁ (σ₂' z))
      (J₂ : ∀ z, (Induction.smoothInduced P₂ (σ₂ z)).IntertwiningMap
        (Induction.smoothInduced P₂' (σ₂' z))),
      (∀ z t, ((X z).carrier.symm t : V) = (X 0).carrier.symm t ∧
        ((Y z).carrier.symm t : V) = (X 0).carrier.symm t) →
      ∃ J : ∀ z, (S.inside (family S π hπ z)).representation.IntertwiningMap
          (T.inside (SmoothRep.pullback e (family S π hπ z))).representation,
        (∀ z f g, J z ((X z).equiv (g ⊗ₜ[ℂ] f)) = (Y z).equiv (g ⊗ₜ[ℂ] J₂ z f)) ∧
        (∀ (H : Subgroup L) (K : Subgroup H₂) (Ω : Set ℂ),
          (∀ l : L, ∃ (p : S.innerParabolic.P) (k : H), l = p.val * k.val) →
          (∀ l ∈ H, (θ l).2 ∈ K) → FactorFlatTests σ₂ σ₂' (fun z => (J₂ z).toLinearMap) K Ω →
          InnerFlatTests S T e π hπ J H Ω) ∧
        ∀ (w : L) {M : Type m} [Group M] [TopologicalSpace M] (ρ : Representation ℂ M W₂)
          (ι : M →* S.M.subgroupOf L) (N N' : Subgroup H₂) (v : H₂)
          [MeasurableSpace (WeylQuotient N N' v)]
          [MeasurableSpace (WeylQuotient (S.N.subgroupOf L) (T.N.subgroupOf L) w)]
          (μ : Measure (WeylQuotient N N' v))
          (ν : Measure (WeylQuotient (S.N.subgroupOf L) (T.N.subgroupOf L) w))
          (κ : WeylQuotient N N' v ≃ᵐ WeylQuotient (S.N.subgroupOf L) (T.N.subgroupOf L) w)
          (z r : ℂ), Continuous ι →
          (∀ (x : M) (a : V), (X z).carrier (π z (subgroupOfContinuousEquiv S.levi_le (ι x)) a) =
            TensorProduct.map LinearMap.id (ρ x) ((X z).carrier a)) →
          θ w = (1, v) → (∀ y : T.N.subgroupOf L, ∃ u : N', θ y = (1, (u : H₂))) →
          MeasurePreserving κ μ ν →
          (∀ (y : T.N.subgroupOf L) (u : N'), θ y = (1, (u : H₂)) →
            κ (Quotient.mk _ u) = Quotient.mk _ y) →
          (∀ f : Induction.SmoothFunctions P₂ (σ₂ z),
            HasWeylIntegral ρ N N' v μ (Induction.eval P₂ (σ₂ z) f) 1
              (r • Induction.eval P₂' (σ₂' z) (J₂ z f) 1)) →
          ∀ φ : S.inside (family S π hπ z),
            HasWeylIntegral ((π z).comp (subgroupOfContinuousEquiv S.levi_le).toMonoidHom)
              (S.N.subgroupOf L) (T.N.subgroupOf L) w ν φ.1.1 1 (r • (J z φ).1.1 1))

end Langlands.Endoscopy.CoTempered
