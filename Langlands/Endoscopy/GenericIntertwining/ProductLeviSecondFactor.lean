import Langlands.Endoscopy.GenericIntertwining.ProductLevi
import Langlands.Endoscopy.GenericIntertwining.NormalizedStep

/-! # Normalized operators acting on the second factor of a product outer Levi -/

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
a line of operators on the second factor induction. The carriers of the product
structures do not depend on the parameter; `M₂` acts on the second tensor factor
through `ι₂`; the representative `w` corresponds to `(1, w₂)`, the target radical
of `L` lies in `1 × N₂'`, and `κ` matches the two Weyl quotients and their
measures. Near `s`, away from `s`, the inner operator is `r z`⁻¹ times the Weyl
integral on `L` and the factor operator is `r z`⁻¹ times the Weyl integral on
`H₂`. Every pair of a first factor function and a second factor function at zero
extends to a line along which both operators have meromorphic coefficients on
`Ω`, continuous at zero. -/
structure SecondLine (S T : Refinement D) (w : L) (e : T.M ≃ₜ* S.M)
    (π : ℂ → Representation ℂ S.M V) (hπ : ∀ z, IsSmooth (π z))
    (θ : L ≃ₜ* H₁ × H₂) {P₁ : Subgroup H₁} {P₂ P₂' : Subgroup H₂}
    [CompactSpace (Induction.LeftQuotient P₁)] [CompactSpace (Induction.LeftQuotient P₂)]
    [CompactSpace (Induction.LeftQuotient P₂')]
    (σ₁ : Representation ℂ P₁ W₁) (σ₂ : ℂ → Representation ℂ P₂ W₂)
    (σ₂' : ℂ → Representation ℂ P₂' W₂)
    (X : ∀ z, ProductLevi S (Refinement.family S π hπ z) θ σ₁ (σ₂ z))
    (Y : ∀ z, ProductLevi T (SmoothRep.pullback e (Refinement.family S π hπ z)) θ σ₁ (σ₂' z))
    (J : ∀ z, (S.inside (Refinement.family S π hπ z)).representation.IntertwiningMap
      (T.inside (SmoothRep.pullback e (Refinement.family S π hπ z))).representation)
    (J₂ : ∀ z, Induction.SmoothFunctions P₂ (σ₂ z) →ₗ[ℂ] Induction.SmoothFunctions P₂' (σ₂' z))
    {M₂ : Type m} [Group M₂] [TopologicalSpace M₂] (ρ₂ : ℂ → Representation ℂ M₂ W₂)
    (ι₂ : M₂ →* S.M.subgroupOf L) (N₂ N₂' : Subgroup H₂) (w₂ : H₂)
    [MeasurableSpace (WeylQuotient N₂ N₂' w₂)]
    [MeasurableSpace (WeylQuotient (S.N.subgroupOf L) (T.N.subgroupOf L) w)]
    (ν₂ : Measure (WeylQuotient N₂ N₂' w₂))
    (ν : Measure (WeylQuotient (S.N.subgroupOf L) (T.N.subgroupOf L) w))
    (κ : WeylQuotient N₂ N₂' w₂ ≃ᵐ WeylQuotient (S.N.subgroupOf L) (T.N.subgroupOf L) w)
    (r : ℂ → ℂ) (s : ℂ) (Ω : Set ℂ) : Prop where
  carrier : ∀ z t, ((X z).carrier.symm t : V) = (X 0).carrier.symm t ∧
    ((Y z).carrier.symm t : V) = (X 0).carrier.symm t
  continuous : Continuous ι₂
  levi : ∀ z (x : M₂) (a : V),
    (X z).carrier (π z (subgroupOfContinuousEquiv S.levi_le (ι₂ x)) a) =
      TensorProduct.map LinearMap.id (ρ₂ z x) ((X z).carrier a)
  representative : θ w = (1, w₂)
  radical : ∀ y : T.N.subgroupOf L, ∃ y₂ : N₂', θ y = (1, (y₂ : H₂))
  measure : MeasurePreserving κ ν₂ ν
  quotient : ∀ (y : T.N.subgroupOf L) (y₂ : N₂'), θ y = (1, (y₂ : H₂)) →
    κ (Quotient.mk _ y₂) = Quotient.mk _ y
  inner : ∀ᶠ z in 𝓝[≠] s, ∀ φ : S.inside (Refinement.family S π hπ z),
    HasWeylIntegral ((π z).comp (subgroupOfContinuousEquiv S.levi_le).toMonoidHom)
      (S.N.subgroupOf L) (T.N.subgroupOf L) w ν φ.1.1 1 (r z • (J z φ).1.1 1)
  factor : ∀ᶠ z in 𝓝[≠] s, ∀ (g : Induction.SmoothFunctions P₂ (σ₂ z)) (h : H₂),
    HasWeylIntegral (ρ₂ z) N₂ N₂' w₂ ν₂ (Induction.eval P₂ (σ₂ z) g) h
      (r z • Induction.eval P₂' (σ₂' z) (J₂ z g) h)
  regular : ∀ (f₁ : Induction.SmoothFunctions P₁ σ₁)
      (g₀ : Induction.SmoothFunctions P₂ (σ₂ 0)),
    ∃ g : ∀ z, Induction.SmoothFunctions P₂ (σ₂ z), g 0 = g₀ ∧
      ∀ (l : L) (ℓ : Module.Dual ℂ V) (h : H₂) (ℓ₂ : Module.Dual ℂ W₂),
        let a := fun z => ℓ ((J z ((X z).equiv (f₁ ⊗ₜ[ℂ] g z))).1.1 l)
        let b := fun z => ℓ₂ (Induction.eval P₂' (σ₂' z) (J₂ z (g z)) h)
        MeromorphicOn a Ω ∧ MeromorphicOn b Ω ∧ ContinuousAt a 0 ∧ ContinuousAt b 0

end ProductLevi

/-- Descent of a normalized operator to the second factor of a product outer Levi,
as in the application of KMSW Lemma 2.7.2 in the proof of AGIKMS Lemma 6.2.1: if
`L ≅ H₁ × H₂` and the inner normalized operator on `L` and a normalized operator
`J₂` on the induction from `H₂` are given by the same normalized Weyl integral
near `s`, then at zero the inner operator acts as `id ⊗ J₂ 0` under the two
product structures. -/
def ProductLevi.SecondNormalizedStatement : Prop :=
  ∀ {G : Type u} [Group G] [TopologicalSpace G] [LocallyCompactSpace G]
    [NonarchimedeanGroup G] {Q L U : Subgroup G} {D : OuterParabolic Q L U}
    (S T : Refinement D) (w : L) (e : T.M ≃ₜ* S.M), IsClosed (S.M : Set G) →
    ∀ {V : Type v} [AddCommGroup V] [Module ℂ V]
      (π : ℂ → Representation ℂ S.M V) (hπ : ∀ z, IsSmooth (π z))
      {H₁ : Type u₁} {H₂ : Type u₂} [Group H₁] [Group H₂]
      [TopologicalSpace H₁] [TopologicalSpace H₂]
      [LocallyCompactSpace H₁] [LocallyCompactSpace H₂]
      [NonarchimedeanGroup H₁] [NonarchimedeanGroup H₂]
      (θ : L ≃ₜ* H₁ × H₂) {P₁ : Subgroup H₁} {P₂ P₂' : Subgroup H₂}
      [CompactSpace (Induction.LeftQuotient P₁)] [CompactSpace (Induction.LeftQuotient P₂)]
      [CompactSpace (Induction.LeftQuotient P₂')]
      {W₁ : Type w₁} {W₂ : Type w₂} [AddCommGroup W₁] [Module ℂ W₁]
      [AddCommGroup W₂] [Module ℂ W₂]
      (σ₁ : Representation ℂ P₁ W₁) (σ₂ : ℂ → Representation ℂ P₂ W₂)
      (σ₂' : ℂ → Representation ℂ P₂' W₂)
      (X : ∀ z, ProductLevi S (Refinement.family S π hπ z) θ σ₁ (σ₂ z))
      (Y : ∀ z, ProductLevi T (SmoothRep.pullback e (Refinement.family S π hπ z)) θ σ₁ (σ₂' z))
      (J : ∀ z, (S.inside (Refinement.family S π hπ z)).representation.IntertwiningMap
        (T.inside (SmoothRep.pullback e (Refinement.family S π hπ z))).representation)
      (J₂ : ∀ z, Induction.SmoothFunctions P₂ (σ₂ z) →ₗ[ℂ]
        Induction.SmoothFunctions P₂' (σ₂' z))
      {M₂ : Type m} [Group M₂] [TopologicalSpace M₂] (ρ₂ : ℂ → Representation ℂ M₂ W₂)
      (ι₂ : M₂ →* S.M.subgroupOf L) (N₂ N₂' : Subgroup H₂) (w₂ : H₂)
      [MeasurableSpace (WeylQuotient N₂ N₂' w₂)]
      [MeasurableSpace (WeylQuotient (S.N.subgroupOf L) (T.N.subgroupOf L) w)]
      (ν₂ : Measure (WeylQuotient N₂ N₂' w₂))
      (ν : Measure (WeylQuotient (S.N.subgroupOf L) (T.N.subgroupOf L) w))
      (κ : WeylQuotient N₂ N₂' w₂ ≃ᵐ WeylQuotient (S.N.subgroupOf L) (T.N.subgroupOf L) w)
      (r : ℂ → ℂ) (s : ℂ) (Ω : Set ℂ),
      IsPreconnected Ω → s ∈ Ω → 0 ∈ Ω → (∀ᶠ z in 𝓝[≠] s, r z ≠ 0) →
      ProductLevi.SecondLine S T w e π hπ θ σ₁ σ₂ σ₂' X Y J J₂ ρ₂ ι₂ N₂ N₂' w₂ ν₂ ν κ
        r s Ω →
      ∀ t, J 0 ((X 0).equiv t) = (Y 0).equiv (TensorProduct.map LinearMap.id (J₂ 0) t)

end Langlands.Endoscopy.GenericIntertwining
