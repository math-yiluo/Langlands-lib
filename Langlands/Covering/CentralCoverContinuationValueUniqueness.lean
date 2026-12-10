import Langlands.Covering.CentralCoverSmoothEisensteinStatements
import Langlands.Global.AdelicEisensteinRegularRegion
import Langlands.Analysis.Meromorphic.ContinuationUniqueness
import Langlands.Analysis.Meromorphic.CoordinateGluing

/-! # Uniqueness of the values of continuations on a covering

Two continuations of the same operation, each meromorphic in linear coordinates and agreeing
with the operation on a regular region, have the same value at every parameter where both
are holomorphic.
-/

noncomputable section

universe u v

open CategoryTheory AlgebraicGeometry TensorProduct Set Filter Topology
open scoped CategoryTheory.MonObj TensorProduct Manifold

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace Langlands.Covering.CentralCover

open Langlands.Analysis.Meromorphic Langlands.Global Langlands.Global.AdelicGroupPoints
  Langlands.GroupScheme Langlands.Automorphic.GroupSchemeFunctions

/-- Scalar meromorphic uniqueness on the entire coordinate space, from agreement on the
intersection of the two domains of holomorphy with one nonempty open set. -/
theorem eqOn_of_isMeromorphicOn_of_eqOn_isOpen {n : ℕ}
    {f₁ f₂ : (Fin n → ℂ) → ℂ} {D₁ D₂ O : Set (Fin n → ℂ)}
    (h₁ : IsMeromorphicOn 𝓘(ℂ, Fin n → ℂ) f₁ D₁)
    (h₂ : IsMeromorphicOn 𝓘(ℂ, Fin n → ℂ) f₂ D₂)
    (hO : IsOpen O) (hne : O.Nonempty) (heq : EqOn f₁ f₂ (O ∩ (D₁ ∩ D₂))) :
    EqOn f₁ f₂ (D₁ ∩ D₂) := by
  have hloc {f : (Fin n → ℂ) → ℂ} {D : Set (Fin n → ℂ)}
      (hf : IsMeromorphicOn 𝓘(ℂ, Fin n → ℂ) f D) : HasLocalDenominators f D univ := by
    intro s _
    obtain ⟨U, hU, hUc, hsU, q, a, hq, hqne, ha, hqa⟩ := hf.2.2.2 s
    exact ⟨U, hU, hUc.isPreconnected, hsU, q, a, mdifferentiableOn_iff_differentiableOn.mp hq,
      hqne, differentiableOn_of_isHolomorphicOn ha, fun t ht => by
        simpa only [smul_eq_mul] using hqa t ht⟩
  obtain ⟨s, hs⟩ := hne
  intro t ht
  exact eq_of_hasLocalDenominators (Ω := univ) isOpen_univ isPreconnected_univ
    h₁.1 h₂.1 (h₁.2.1.closure_eq ▸ subset_rfl) (h₂.2.1.closure_eq ▸ subset_rfl)
    (differentiableOn_of_isHolomorphicOn h₁.2.2.1).continuousOn
    (differentiableOn_of_isHolomorphicOn h₂.2.2.1).continuousOn
    (hloc h₁) (hloc h₂) (mem_univ s)
    (eventually_of_mem (hO.mem_nhds hs) fun t htO ht₁ ht₂ => heq ⟨htO, ht₁, ht₂⟩)
    t (mem_univ t) ht.1 ht.2

/-- Two continuations of one operation agree wherever both are holomorphic, provided the
regular regions decrease with the threshold and are open and nonempty in linear
coordinates. -/
theorem IsCoverMeromorphicContinuationOn.eq_of_mem {X : Type*} [AddCommGroup X] [Module ℂ X]
    {E : Type v} {regular : ℝ → X → Prop}
    (hmono : ∀ {R R' : ℝ} {x : X}, R ≤ R' → regular R' x → regular R x)
    (hopen : ∀ (R : ℝ) (n : ℕ) (e : (Fin n → ℂ) ≃ₗ[ℂ] X), IsOpen {s | regular R (e s)})
    (hne : ∀ (R : ℝ) (n : ℕ) (e : (Fin n → ℂ) ≃ₗ[ℂ] X), {s | regular R (e s)}.Nonempty)
    {original c₁ c₂ : X → E → ℂ} {D₁ D₂ : Set X}
    (h₁ : IsCoverMeromorphicContinuationOn regular original c₁ D₁)
    (h₂ : IsCoverMeromorphicContinuationOn regular original c₂ D₂)
    {x : X} (hx₁ : x ∈ D₁) (hx₂ : x ∈ D₂) : c₁ x = c₂ x := by
  obtain ⟨hm₁, R₁, hR₁⟩ := h₁
  obtain ⟨hm₂, R₂, hR₂⟩ := h₂
  funext g
  have hfd : FiniteDimensional ℂ X := (hm₁ g).1
  let e : (Fin (Module.finrank ℂ X) → ℂ) ≃ₗ[ℂ] X := (Module.finBasis ℂ X).equivFun.symm
  have key := eqOn_of_isMeromorphicOn_of_eqOn_isOpen ((hm₁ g).2 _ e) ((hm₂ g).2 _ e)
    (hopen (max R₁ R₂) _ e) (hne (max R₁ R₂) _ e) (by
      rintro s ⟨hs, -, -⟩
      have hs' : regular (max R₁ R₂) (e s) := hs
      simp only [Function.comp_apply]
      rw [hR₁ _ (hmono (le_max_left _ _) hs'), hR₂ _ (hmono (le_max_right _ _) hs')])
  have hx : e.symm x ∈ e ⁻¹' D₁ ∩ e ⁻¹' D₂ := by
    simp only [mem_inter_iff, mem_preimage, LinearEquiv.apply_symm_apply]
    exact ⟨hx₁, hx₂⟩
  simpa only [Function.comp_apply, LinearEquiv.apply_symm_apply] using key hx

section Regular

variable {F : Type u} [Field F]
  {G P M : GroupScheme (Spec (CommRingCat.of F))} {A : CommGroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]
  {p : P ⟶ G} {l : M ⟶ P} {a : A.toGrp ⟶ M} (r : ParabolicRootPresentation p l a)
  [Mono r.data.i.hom.hom.left] [Fintype (relativeWeylGroup r.data.i)]
  [Mono (CommGroupScheme.groupHom r.data.f).hom.hom.left]
  (hA : IsSplitTorus A.toGrp) (hT : IsSplitTorus r.data.T.toGrp)

/-- Uniqueness of continuation values for the regular parameters of a parabolic root
presentation. -/
theorem IsCoverMeromorphicContinuationOn.eq_of_mem_regularParameter {E : Type v}
    {original c₁ c₂ : ComplexCharacterParameter F P → E → ℂ}
    {D₁ D₂ : Set (ComplexCharacterParameter F P)}
    (h₁ : IsCoverMeromorphicContinuationOn (r.IsRegularParameter hA hT) original c₁ D₁)
    (h₂ : IsCoverMeromorphicContinuationOn (r.IsRegularParameter hA hT) original c₂ D₂)
    {x : ComplexCharacterParameter F P} (hx₁ : x ∈ D₁) (hx₂ : x ∈ D₂) : c₁ x = c₂ x :=
  IsCoverMeromorphicContinuationOn.eq_of_mem
    (fun hRR' h α hα => hRR'.trans_lt (h α hα))
    (fun R _ e => r.isOpen_regularParameter_inCoordinates hA hT R e)
    (fun R _ e => r.nonempty_regularParameter_inCoordinates hA hT R e) h₁ h₂ hx₁ hx₂

end Regular

end Langlands.Covering.CentralCover
