import Langlands.Analysis.HilbertSchmidtIntegralKernel
import Langlands.Representation.Archimedean.SmoothHilbertTransport
import Langlands.Representation.RealReductive.Character
import Langlands.Representation.RealReductive.HilbertRepresentationIsometry
import Langlands.Representation.RealReductive.RegularCharacter

/-! # Realization of tempered regular characters in arbitrary Hilbert universes -/

noncomputable section

open Langlands.Analysis.OperatorIdeals Langlands.Archimedean MeasureTheory
open scoped Langlands.RealReductive

set_option autoImplicit false

namespace Langlands.RealReductive

universe u v w w'

private theorem exists_countableHilbertBasis {V : Type w} [NormedAddCommGroup V]
    [InnerProductSpace ℂ V] [CompleteSpace V] [TopologicalSpace.SeparableSpace V] :
    ∃ s : Set ℕ, Nonempty (HilbertBasis (ULift.{w'} s) ℂ V) := by
  obtain ⟨ι, b, -⟩ := exists_hilbertBasis ℂ V
  let : Countable ι := countable_of_hilbertBasis b
  obtain ⟨f, hf⟩ := exists_injective_nat ι
  let e : ι ≃ ULift.{w'} (Set.range f) := (Equiv.ofInjective f hf).trans Equiv.ulift.symm
  refine ⟨Set.range f, ⟨HilbertBasis.mk (b.orthonormal.comp e.symm e.symm.injective) ?_⟩⟩
  change ⊤ ≤ (Submodule.span ℂ (Set.range (b ∘ e.symm))).topologicalClosure
  rw [Set.range_comp, e.symm.surjective.range_eq, Set.image_univ, b.dense_span]

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G} [MeasurableSpace R.zeroGroup] [BorelSpace R.zeroGroup]

private theorem isTempered_of_intertwining
    {π : HilbertRepresentation.{v, w} G} {τ : HilbertRepresentation.{v, w'} G}
    (e : π.Space ≃ₗᵢ[ℂ] τ.Space)
    (he : ∀ (g : G) (x : π.Space), e (π.action g x) = τ.action g (e x))
    {μ : Measure R.zeroGroup} (h : IsTempered R π μ) : IsTempered R τ μ := by
  have hs := symm_intertwining_of_linearIsometryEquiv e he
  refine ⟨?_, ?_⟩
  · intro g x y
    obtain ⟨x, rfl⟩ := e.surjective x
    obtain ⟨y, rfl⟩ := e.surjective y
    rw [← he, ← he, e.inner_map_map, e.inner_map_map]
    exact h.1 g x y
  · intro p hp x hx y hy
    obtain ⟨x, rfl⟩ := e.surjective x
    obtain ⟨y, rfl⟩ := e.surjective y
    have hx' := mem_kFiniteVectors_of_intertwining e.symm.toLinearEquiv.toLinearMap hs hx
    have hy' := mem_kFiniteVectors_of_intertwining e.symm.toLinearEquiv.toLinearMap hs hy
    simp only [LinearEquiv.coe_coe, LinearIsometryEquiv.coe_toLinearEquiv,
      LinearIsometryEquiv.symm_apply_apply] at hx' hy'
    simpa only [← he, e.inner_map_map] using h.2 p hp x hx' y hy'

/-- Every regular character of an irreducible tempered representation is realized in
any Hilbert space universe, with the same scalar action on the split component. -/
theorem exists_temperedRegularCharacter_in_universe
    (π : HilbertRepresentation.{v, w} G) (hirr : π.IsIrreducible)
    {μ : Measure R.zeroGroup} (htempered : IsTempered R π μ)
    {χ : R.splitComponent →* ℂˣ} (hsplit : HasSplitCharacter R π χ⁻¹)
    {Θ : R.zeroGroup → ℂ} (hΘ : IsRegularCharacterFunction π χ μ Θ) :
    ∃ τ : HilbertRepresentation.{v, w'} G,
      τ.IsIrreducible ∧ IsTempered R τ μ ∧ HasSplitCharacter R τ χ⁻¹ ∧
        IsRegularCharacterFunction τ χ μ Θ := by
  let := R.secondCountableTopology
  let := separableSpace_of_isTopologicallyIrreducible π.continuous_action hirr
  obtain ⟨s, ⟨b⟩⟩ := exists_countableHilbertBasis (V := π.Space)
  let V := lp (fun _ : ULift.{w'} s => ℂ) 2
  let e : π.Space ≃ₗᵢ[ℂ] V := b.repr
  let action : G →* (V →L[ℂ] V) :=
    Archimedean.transportRepresentation e.toContinuousLinearEquiv π.action
  have haction : IsContinuousRepresentation action :=
    π.continuous_action.transport e.toContinuousLinearEquiv
  let τ : HilbertRepresentation.{v, w'} G :=
    { Space := V
      action := action
      continuous_action := haction }
  have he (g : G) (x : π.Space) : e (π.action g x) = τ.action g (e x) :=
    (Archimedean.transportRepresentation_apply_image e.toContinuousLinearEquiv π.action g x).symm
  refine ⟨τ, IsTopologicallyIrreducible.of_linearIsometryEquiv e he hirr,
    isTempered_of_intertwining e he htempered, ?_, ?_⟩
  · intro a y
    obtain ⟨x, rfl⟩ := e.surjective y
    rw [← he, hsplit a x, map_smul]
  · exact ⟨hΘ.1, hΘ.2.1, fun f hf => (hΘ.2.2 f hf).of_linearIsometryEquiv e he⟩

end Langlands.RealReductive
