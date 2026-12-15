import Langlands.Endoscopy.Real.OuterCoset
import Langlands.Representation.RealReductive.IndexTwoExtensionStatement

/-! # From matching up to equivalence to matching on a fixed Hilbert space -/

open scoped SemidirectProduct
open Langlands.RealReductive

noncomputable section
namespace Langlands.Endoscopy.Real

universe u v w s t

/-- Forget boundedness of the operators, retaining their action on the same space. -/
def linearAction {G : Type u} [Group G] [TopologicalSpace G]
    (π : HilbertRepresentation.{u,w} G) : Representation ℂ G π.Space where
  toFun g := (π.action g).toLinearMap
  map_one' := by rw [map_one]; rfl
  map_mul' g h := by rw [map_mul]; rfl

section
variable {G : Type u} [Group G] [TopologicalSpace G]
  {A : Type v} [Group A] [TopologicalSpace A] {φ : A →* MulAut G}
  {C : Type t} [Group C] {q : C →* A} {η : q.ker →* ℂˣ}

/-- Tensoring a label by a component character corresponds to tensoring the
upstairs representation by the pullback character, up to continuous equivalence. -/
def MatchesUpToEquivalence (R : ComponentExtension q η →
    HilbertRepresentation.{max u v,s} (G ⋊[φ] A)) : Prop :=
  ∀ ρ (χ : A →* ℂˣ), ∃ e : (R ρ).Space ≃L[ℂ] (R (ρ.twist χ)).Space,
    ∀ p x, (R (ρ.twist χ)).action p (e x) = (χ p.right : ℂ) • e ((R ρ).action p x)

/-- Exact matching on the fixed space compatible with every bounded intertwiner
from the connected representation to the restriction. -/
def HasUniqueFixedMatching (π : HilbertRepresentation.{u,w} G)
    (R : ComponentExtension q η → HilbertRepresentation.{max u v,s} (G ⋊[φ] A)) : Prop :=
  ∃! M : ComponentExtension q η → SemidirectExtension φ (linearAction π),
    IsEquivariantMatching M ∧ ∀ ρ (j : π.Space →L[ℂ] (R ρ).Space),
      (∀ g x, j (π.action g x) = (R ρ).action (SemidirectProduct.inl g) (j x)) →
      ∀ p x, j ((M ρ).val p x) = (R ρ).action p (j x)
end

/-- Equivariant transport from representatives whose restrictions are equivalent
   to a fixed irreducible unitary representation. -/
def ExtensionTransportStatement : Prop :=
  ∀ {G : Type u} [Group G] [TopologicalSpace G]
    {A : Type v} [Group A] [TopologicalSpace A] {φ : A →* MulAut G}
    {C : Type t} [Group C] {q : C →* A} {η : q.ker →* ℂˣ}
    (π : HilbertRepresentation.{u,w} G), π.IsIrreducible → π.IsUnitary →
    ∀ R : ComponentExtension q η → HilbertRepresentation.{max u v,s} (G ⋊[φ] A),
      (∀ ρ, ∃ e : π.Space ≃L[ℂ] (R ρ).Space,
        ∀ g x, e (π.action g x) = (R ρ).action (SemidirectProduct.inl g) (e x)) →
      MatchesUpToEquivalence R → HasUniqueFixedMatching π R

/-- In the stable index-two case, containment on restriction suffices, assuming
both the index-two theorem and transport for equivalent restrictions. -/
theorem ExtensionTransportStatement.of_indexTwo (h : ExtensionTransportStatement.{u,v,w,s,t})
    (hi : IndexTwoExtensionStatement.{u,v,w,s})
    {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {A : Type v} [Group A] [TopologicalSpace A] [DiscreteTopology A]
    (a : A) (ha : a ≠ 1) (hA : ∀ b : A, b = 1 ∨ b = a)
    (φ : A →* MulAut G) (hc : Continuous (φ a : G → G))
    {C : Type t} [Group C] {q : C →* A} {η : q.ker →* ℂˣ}
    (π : HilbertRepresentation.{u,w} G) (hir : π.IsIrreducible) (hu : π.IsUnitary)
    (hs : ∃ U : π.Space ≃ₗᵢ[ℂ] π.Space, ∀ g x, U (π.action g x) = π.action (φ a g) (U x))
    (R : ComponentExtension q η → HilbertRepresentation.{max u v,s} (G ⋊[φ] A))
    (hr : ∀ ρ, (R ρ).IsIrreducible ∧ (R ρ).IsUnitary)
    (hj : ∀ ρ, ∃ j : π.Space →ₗᵢ[ℂ] (R ρ).Space,
      ∀ g x, j (π.action g x) = (R ρ).action (SemidirectProduct.inl g) (j x))
    (hm : MatchesUpToEquivalence R) : HasUniqueFixedMatching π R := by
  refine h π hir hu R ?_ hm
  intro ρ
  obtain ⟨j, hj'⟩ := hj ρ
  have hsurj := (hi a ha hA φ hc π hir hu hs).2 (R ρ) (hr ρ).1 (hr ρ).2 j hj'
  exact ⟨(LinearIsometryEquiv.ofSurjective j hsurj).toContinuousLinearEquiv, hj'⟩

end Langlands.Endoscopy.Real
