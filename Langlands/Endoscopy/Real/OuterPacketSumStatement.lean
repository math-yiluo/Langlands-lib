import Langlands.Endoscopy.Real.PacketStabilityStatement
import Langlands.Endoscopy.Real.StableExtensionFibreStatement
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-! # The two outer packet sums at index two -/

open MeasureTheory SemidirectProduct Langlands.RealReductive

namespace Langlands.Endoscopy.Real

universe u v w s t i

section
variable {G : Type u} [Group G] [TopologicalSpace G]
  {A : Type v} [Group A] [TopologicalSpace A] {φ : A →* MulAut G}
  {C : Type t} [Group C] {q : C →* A} {I : Type i} [Fintype I]
  (η : I → q.ker →* ℂˣ) (π : I → HilbertRepresentation.{u,w} G)
  (R : ∀ k, ComponentExtension q (η k) → HilbertRepresentation.{max u v,s} (G ⋊[φ] A))
  (H : Subgroup G) [MeasurableSpace H] [BorelSpace H] (μ : Measure H) (f : G → ℂ) (r : C)

/-- Sum over the stable members, evaluated in the spaces of the labelled
representatives. The dual character at `r⁻¹` scales the component operator
inside the integrated trace. -/
def HasStableCosetSum (z : ℂ) : Prop :=
  ∃ (S : Finset I) (b : I → ℂ),
    (∀ k, k ∈ S ↔ ∃ U : (π k).Space ≃ₗᵢ[ℂ] (π k).Space,
      ∀ g x, U ((π k).action g x) = (π k).action (φ (q r)⁻¹ g) (U x)) ∧
    (∀ k ∈ S, ∃ ρ : ComponentExtension q (η k),
      HasTwistedTraceOn ((R k ρ).action.comp inl) H μ f
        ((((ρ.val r⁻¹)⁻¹ : ℂˣ) : ℂ) • (R k ρ).action (inr (q r)⁻¹)) (b k)) ∧
    z = ∑ k ∈ S, b k

/-- The full sum in the original spaces, for every family of bounded extensions.
Existence of such a family is part of the predicate. -/
def HasOuterExtensionSum (z : ℂ) : Prop :=
  let Ext := ∀ k, (G ⋊[φ] A) →* ((π k).Space →L[ℂ] (π k).Space)
  (∃ P : Ext, ∀ k, (P k).comp inl = (π k).action) ∧
  ∀ P : Ext, (∀ k, (P k).comp inl = (π k).action) →
    ∃ (ρ : ∀ k, ComponentExtension q (η k)) (c : I → ℂ),
      (∀ k, IsPacketExtension (π k) (R k) (ρ k) (P k) ∧
        HasTwistedTraceOn (π k).action H μ f (P k (inr (q r)⁻¹)) (c k)) ∧
      z = ∑ k, ((ρ k).val r : ℂ) * c k
end

/-- With separated lifts over every connected packet member, the stable coset
sum exists uniquely and agrees with the extension sum for every choice. -/
def OuterPacketSumStatement : Prop :=
  ∀ {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {A : Type v} [Group A] [TopologicalSpace A] [DiscreteTopology A]
    (a : A) (_ : a ≠ 1) (_ : ∀ b : A, b = 1 ∨ b = a)
    (φ : A →* MulAut G) (_ : Continuous (φ a : G → G))
    {C : Type t} [CommGroup C] [Finite C] (q : C →* A), Function.Surjective q →
    ∀ {I : Type i} [Fintype I] (η : I → q.ker →* ℂˣ)
      (π : I → HilbertRepresentation.{u,w} G)
      (R : ∀ k, ComponentExtension q (η k) → HilbertRepresentation.{max u v,s} (G ⋊[φ] A)),
      (∀ k, (π k).IsIrreducible ∧ (π k).IsUnitary ∧ IsSeparatedPacketLift (π k) (R k)) →
      ∀ (H : Subgroup G) [MeasurableSpace H] [BorelSpace H] (μ : Measure H)
        (f : G → ℂ) (r : C), (q r)⁻¹ = a →
        (∀ k, ∃ c, HasTraceOn (π k).action H μ f c) →
        (∃! z, HasStableCosetSum η π R H μ f r z) ∧
          ∀ z, HasStableCosetSum η π R H μ f r z ↔ HasOuterExtensionSum η π R H μ f r z

end Langlands.Endoscopy.Real
