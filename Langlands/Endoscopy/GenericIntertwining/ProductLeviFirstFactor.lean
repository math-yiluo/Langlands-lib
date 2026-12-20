import Langlands.Endoscopy.GenericIntertwining.ProductLevi
import Langlands.Endoscopy.GenericIntertwining.NormalizedStep

/-! # Normalized operators acting on the first factor of a product outer Levi -/

noncomputable section

namespace Langlands.Endoscopy.GenericIntertwining

open Filter MeasureTheory Aubert.General
open scoped TensorProduct _root_.Topology

universe u v u₁ u₂ w₁ w₂ m

namespace ProductLevi

variable {G : Type u} [Group G] [TopologicalSpace G] [LocallyCompactSpace G]
  [NonarchimedeanGroup G] {Q L U : Subgroup G} {D : OuterParabolic Q L U}
  {V : Type v} [AddCommGroup V] [Module ℂ V]
  {H₁ : Type u₁} {H₂ : Type u₂} [Group H₁] [Group H₂]
  [TopologicalSpace H₁] [TopologicalSpace H₂]
  [LocallyCompactSpace H₁] [LocallyCompactSpace H₂]
  [NonarchimedeanGroup H₁] [NonarchimedeanGroup H₂]
  {W₁ : Type w₁} {W₂ : Type w₂} [AddCommGroup W₁] [Module ℂ W₁]
  [AddCommGroup W₂] [Module ℂ W₂]

/-- A line of inner operators on a product outer Levi `L ≅ H₁ × H₂` together with
a line of operators on the first factor induction. The carriers of the product
structures do not depend on the parameter; `M₁` acts on the first tensor factor
through `ι₁`; the representative `w` corresponds to `(w₁, 1)`, the target radical
of `L` lies in `N₁' × 1`, and `κ` matches the two Weyl quotients and their
measures. Near `s`, away from `s`, the inner operator is `r z`⁻¹ times the Weyl
integral on `L` and the factor operator is `r z`⁻¹ times the Weyl integral on
`H₁`. Every pair of a first factor function at zero and a second factor function
extends to a line along which both operators have meromorphic coefficients on
`Ω`, continuous at zero. -/
structure FirstLine (S T : Refinement D) (w : L) (e : T.M ≃ₜ* S.M)
    (π : ℂ → Representation ℂ S.M V) (hπ : ∀ z, IsSmooth (π z))
    (θ : L ≃ₜ* H₁ × H₂) {P₁ P₁' : Subgroup H₁} {P₂ : Subgroup H₂}
    [CompactSpace (Induction.LeftQuotient P₁)] [CompactSpace (Induction.LeftQuotient P₁')]
    [CompactSpace (Induction.LeftQuotient P₂)]
    (σ₁ : ℂ → Representation ℂ P₁ W₁) (σ₁' : ℂ → Representation ℂ P₁' W₁)
    (σ₂ : Representation ℂ P₂ W₂)
    (X : ∀ z, ProductLevi S (Refinement.family S π hπ z) θ (σ₁ z) σ₂)
    (Y : ∀ z, ProductLevi T (SmoothRep.pullback e (Refinement.family S π hπ z)) θ (σ₁' z) σ₂)
    (J : ∀ z, (S.inside (Refinement.family S π hπ z)).representation.IntertwiningMap
      (T.inside (SmoothRep.pullback e (Refinement.family S π hπ z))).representation)
    (J₁ : ∀ z, Induction.SmoothFunctions P₁ (σ₁ z) →ₗ[ℂ] Induction.SmoothFunctions P₁' (σ₁' z))
    {M₁ : Type m} [Group M₁] [TopologicalSpace M₁] (ρ₁ : ℂ → Representation ℂ M₁ W₁)
    (ι₁ : M₁ →* S.M.subgroupOf L) (N₁ N₁' : Subgroup H₁) (w₁ : H₁)
    [MeasurableSpace (WeylQuotient N₁ N₁' w₁)]
    [MeasurableSpace (WeylQuotient (S.N.subgroupOf L) (T.N.subgroupOf L) w)]
    (ν₁ : Measure (WeylQuotient N₁ N₁' w₁))
    (ν : Measure (WeylQuotient (S.N.subgroupOf L) (T.N.subgroupOf L) w))
    (κ : WeylQuotient N₁ N₁' w₁ ≃ᵐ WeylQuotient (S.N.subgroupOf L) (T.N.subgroupOf L) w)
    (r : ℂ → ℂ) (s : ℂ) (Ω : Set ℂ) : Prop where
  carrier : ∀ z t, ((X z).carrier.symm t : V) = (X 0).carrier.symm t ∧
    ((Y z).carrier.symm t : V) = (X 0).carrier.symm t
  continuous : Continuous ι₁
  levi : ∀ z (x : M₁) (a : V),
    (X z).carrier (π z (subgroupOfContinuousEquiv S.levi_le (ι₁ x)) a) =
      TensorProduct.map (ρ₁ z x) LinearMap.id ((X z).carrier a)
  representative : θ w = (w₁, 1)
  radical : ∀ y : T.N.subgroupOf L, ∃ y₁ : N₁', θ y = ((y₁ : H₁), 1)
  measure : MeasurePreserving κ ν₁ ν
  quotient : ∀ (y : T.N.subgroupOf L) (y₁ : N₁'), θ y = ((y₁ : H₁), 1) →
    κ (Quotient.mk _ y₁) = Quotient.mk _ y
  inner : ∀ᶠ z in 𝓝[≠] s, ∀ φ : S.inside (Refinement.family S π hπ z),
    HasWeylIntegral ((π z).comp (subgroupOfContinuousEquiv S.levi_le).toMonoidHom)
      (S.N.subgroupOf L) (T.N.subgroupOf L) w ν φ.1.1 1 (r z • (J z φ).1.1 1)
  factor : ∀ᶠ z in 𝓝[≠] s, ∀ (f : Induction.SmoothFunctions P₁ (σ₁ z)) (h : H₁),
    HasWeylIntegral (ρ₁ z) N₁ N₁' w₁ ν₁ (Induction.eval P₁ (σ₁ z) f) h
      (r z • Induction.eval P₁' (σ₁' z) (J₁ z f) h)
  regular : ∀ (f₀ : Induction.SmoothFunctions P₁ (σ₁ 0))
      (g₂ : Induction.SmoothFunctions P₂ σ₂),
    ∃ f : ∀ z, Induction.SmoothFunctions P₁ (σ₁ z), f 0 = f₀ ∧
      ∀ (l : L) (ℓ : Module.Dual ℂ V) (h : H₁) (ℓ₁ : Module.Dual ℂ W₁),
        let a := fun z => ℓ ((J z ((X z).equiv (f z ⊗ₜ[ℂ] g₂))).1.1 l)
        let b := fun z => ℓ₁ (Induction.eval P₁' (σ₁' z) (J₁ z (f z)) h)
        MeromorphicOn a Ω ∧ MeromorphicOn b Ω ∧ ContinuousAt a 0 ∧ ContinuousAt b 0

end ProductLevi

/-- Descent of a normalized operator to the first factor of a product outer Levi,
as in the application of KMSW Lemma 2.7.2 in the proof of AGIKMS Lemma 6.2.1: if
`L ≅ H₁ × H₂` and the inner normalized operator on `L` and a normalized operator
`J₁` on the induction from `H₁` are given by the same normalized Weyl integral
near `s`, then at zero the inner operator acts as `J₁ 0 ⊗ id` under the two
product structures. -/
def ProductLevi.FirstNormalizedStatement : Prop :=
  ∀ {G : Type u} [Group G] [TopologicalSpace G] [LocallyCompactSpace G]
    [NonarchimedeanGroup G] {Q L U : Subgroup G} {D : OuterParabolic Q L U}
    (S T : Refinement D) (w : L) (e : T.M ≃ₜ* S.M), IsClosed (S.M : Set G) →
    ∀ {V : Type v} [AddCommGroup V] [Module ℂ V]
      (π : ℂ → Representation ℂ S.M V) (hπ : ∀ z, IsSmooth (π z))
      {H₁ : Type u₁} {H₂ : Type u₂} [Group H₁] [Group H₂]
      [TopologicalSpace H₁] [TopologicalSpace H₂]
      [LocallyCompactSpace H₁] [LocallyCompactSpace H₂]
      [NonarchimedeanGroup H₁] [NonarchimedeanGroup H₂]
      (θ : L ≃ₜ* H₁ × H₂) {P₁ P₁' : Subgroup H₁} {P₂ : Subgroup H₂}
      [CompactSpace (Induction.LeftQuotient P₁)] [CompactSpace (Induction.LeftQuotient P₁')]
      [CompactSpace (Induction.LeftQuotient P₂)]
      {W₁ : Type w₁} {W₂ : Type w₂} [AddCommGroup W₁] [Module ℂ W₁]
      [AddCommGroup W₂] [Module ℂ W₂]
      (σ₁ : ℂ → Representation ℂ P₁ W₁) (σ₁' : ℂ → Representation ℂ P₁' W₁)
      (σ₂ : Representation ℂ P₂ W₂)
      (X : ∀ z, ProductLevi S (Refinement.family S π hπ z) θ (σ₁ z) σ₂)
      (Y : ∀ z, ProductLevi T (SmoothRep.pullback e (Refinement.family S π hπ z)) θ (σ₁' z) σ₂)
      (J : ∀ z, (S.inside (Refinement.family S π hπ z)).representation.IntertwiningMap
        (T.inside (SmoothRep.pullback e (Refinement.family S π hπ z))).representation)
      (J₁ : ∀ z, Induction.SmoothFunctions P₁ (σ₁ z) →ₗ[ℂ]
        Induction.SmoothFunctions P₁' (σ₁' z))
      {M₁ : Type m} [Group M₁] [TopologicalSpace M₁] (ρ₁ : ℂ → Representation ℂ M₁ W₁)
      (ι₁ : M₁ →* S.M.subgroupOf L) (N₁ N₁' : Subgroup H₁) (w₁ : H₁)
      [MeasurableSpace (WeylQuotient N₁ N₁' w₁)]
      [MeasurableSpace (WeylQuotient (S.N.subgroupOf L) (T.N.subgroupOf L) w)]
      (ν₁ : Measure (WeylQuotient N₁ N₁' w₁))
      (ν : Measure (WeylQuotient (S.N.subgroupOf L) (T.N.subgroupOf L) w))
      (κ : WeylQuotient N₁ N₁' w₁ ≃ᵐ WeylQuotient (S.N.subgroupOf L) (T.N.subgroupOf L) w)
      (r : ℂ → ℂ) (s : ℂ) (Ω : Set ℂ),
      IsPreconnected Ω → s ∈ Ω → 0 ∈ Ω → (∀ᶠ z in 𝓝[≠] s, r z ≠ 0) →
      ProductLevi.FirstLine S T w e π hπ θ σ₁ σ₁' σ₂ X Y J J₁ ρ₁ ι₁ N₁ N₁' w₁ ν₁ ν κ
        r s Ω →
      ∀ t, J 0 ((X 0).equiv t) = (Y 0).equiv (TensorProduct.map (J₁ 0) LinearMap.id t)

end Langlands.Endoscopy.GenericIntertwining
