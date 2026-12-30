import Langlands.Stabilization.Local.WeightedReal.ScaledCentralizerGerm
import Langlands.Stabilization.Local.WeightedReal.CentralizerGermProof
import Langlands.Stabilization.Local.Weighted.ModifiedRhoProof
import Langlands.LinearAlgebra.GMFamilyInducedValues

/-! # Projection and scaling in the real logarithmic table -/

noncomputable section

open Classical Langlands.GMFamily Langlands.Stabilization.Local.Weighted

set_option autoImplicit false

namespace Langlands.Stabilization.Local.WeightedReal.LogGerms

universe u v w x y

section Rays

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {R T U : Finset E} {a L : Submodule ℝ E}

private lemma restrict_smul (a : Submodule ℝ E) (t : ℝ) (x : E) :
    restrictedRoot a (t • x) = t • restrictedRoot a x :=
  map_smul a.orthogonalProjectionOnto t x

private lemma restrict_rays (a : Submodule ℝ E)
    (h : ∀ δ ∈ T, ∃ α ∈ R, ∃ m : ℚ, 0 < m ∧ δ = (m : ℝ) • α) :
    RootsOnAmbientRays R a T := by
  intro β hβ
  obtain ⟨hβ0, hβ⟩ := Finset.mem_erase.mp hβ
  obtain ⟨δ, hδ, rfl⟩ := Finset.mem_image.mp hβ
  obtain ⟨α, hα, m, hm, rfl⟩ := h δ hδ
  rw [restrict_smul] at hβ0 ⊢
  refine ⟨restrictedRoot a α, Finset.mem_erase.mpr ⟨?_, Finset.mem_image_of_mem _ hα⟩,
    m, hm, rfl⟩
  exact fun he => hβ0 (by rw [he, smul_zero])

private lemma rays_trans (h : RootsOnAmbientRays R a U) (g : RootsOnAmbientRays U a T) :
    RootsOnAmbientRays R a T := by
  intro β hβ
  obtain ⟨δ, hδ, n, hn, rfl⟩ := g β hβ
  obtain ⟨α, hα, m, hm, rfl⟩ := h δ hδ
  exact ⟨α, hα, n * m, mul_pos hn hm, by rw [Rat.cast_mul, mul_smul]⟩

-- Fix the equality instance used by the statements before introducing any other instance.
omit [FiniteDimensional ℝ E] in
private def spaceDecidableEq (a : Submodule ℝ E) : DecidableEq a := inferInstance

private lemma rays_descend (h : RootsOnAmbientRays R a T) (l : Submodule ℝ a)
    (d : DecidableEq a) :
    RootsOnAmbientRays (@Finset.erase _ d (restrictedRoots a R) 0) l
      (@Finset.erase _ d (restrictedRoots a T) 0) := by
  rw [Subsingleton.elim d (spaceDecidableEq a)]
  apply restrict_rays
  exact h

/-- A nonzero restriction to `L` is already nonzero on the intermediate space `a`. -/
private lemma rays_below (h : RootsOnAmbientRays R a T) (hle : L ≤ a) :
    RootsOnAmbientRays R L T := by
  intro β hβ
  obtain ⟨hβ0, hβ⟩ := Finset.mem_erase.mp hβ
  obtain ⟨δ, hδ, rfl⟩ := Finset.mem_image.mp hβ
  rw [← restrictedRoot_nested hle δ] at hβ0 ⊢
  have hδ0 : restrictedRoot a δ ≠ 0 := by
    intro he
    apply hβ0
    rw [he, Submodule.coe_zero]
    exact map_zero L.orthogonalProjectionOnto
  obtain ⟨α, hα, m, hm, he⟩ := h _
    (Finset.mem_erase.mpr ⟨hδ0, Finset.mem_image_of_mem _ hδ⟩)
  obtain ⟨γ, hγ, rfl⟩ := Finset.mem_image.mp (Finset.mem_erase.mp hα).2
  rw [he, Submodule.coe_smul, restrict_smul, restrictedRoot_nested hle] at hβ0 ⊢
  refine ⟨restrictedRoot L γ, Finset.mem_erase.mpr ⟨?_, Finset.mem_image_of_mem _ hγ⟩,
    m, hm, rfl⟩
  exact fun hz => hβ0 (by rw [hz, smul_zero])

private lemma scaled_rays {S : Finset E} {B : E → ℚ} (hB : ∀ α ∈ S, 0 < B α)
    (A : Submodule ℝ E) (b : Submodule ℝ A) {R : Finset b} {a : Submodule ℝ b}
    (h : RootsOnAmbientRays R a ((restrictedRoots b ((restrictedRoots A S).erase 0)).erase 0)) :
    ∀ L : Submodule ℝ b, L ≤ a →
      RootsOnAmbientRays R L ((restrictedRoots b (restrictedB S B A)).erase 0) := by
  have hA : RootsOnAmbientRays S A (scaledRoots S B) := by
    apply restrict_rays
    intro δ hδ
    obtain ⟨α, hα, rfl⟩ := Finset.mem_image.mp hδ
    exact ⟨α, hα, (B α)⁻¹, inv_pos.mpr (hB α hα), by rw [Rat.cast_inv]; rfl⟩
  have hb := restrict_rays b (T := restrictedB S B A) (R := (restrictedRoots A S).erase 0) hA
  exact fun _ hl => rays_below (rays_trans h (rays_descend hb a inferInstance)) hl

end Rays

section Lines

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

private lemma pole_line {F : Type v} [NontriviallyNormedField F] {M : Type w} [Group M]
    {H : Type x} [Group H] {T : Finset E} {V : T → Type y}
    [∀ γ, NormedAddCommGroup (V γ)] [∀ γ, NormedSpace F (V γ)]
    (D : SplitRhoModel F M H T V) (u : M)
    (h : ∀ γ, ∃ t : ℝ, (D.tests γ).coroot = t • γ.val) (δ : E) :
    D.ordinary u δ ∈ ℝ ∙ δ := by
  unfold SplitRhoModel.ordinary modifiedRhoSplit splitRho
  apply splitRhoAux_mem_span
  intro γ hγ
  obtain ⟨t, ht⟩ := h ⟨γ, hγ⟩
  rw [rankOneLeading, dite_eq_left hγ]
  apply Submodule.smul_mem
  exact Submodule.mem_span_singleton.mpr ⟨t, ht.symm⟩

private lemma descend_line (b : Submodule ℝ E) {T : Finset E} {c : E → E}
    (h : ∀ γ ∈ T, c γ ∈ ℝ ∙ γ) (δ : b) :
    ∃ s : ℝ, projectedRho b T (splitRho T c) δ = s • δ := by
  suffices hδ : projectedRho b T (splitRho T c) δ ∈ ℝ ∙ δ by
    obtain ⟨s, hs⟩ := Submodule.mem_span_singleton.mp hδ
    exact ⟨s, hs.symm⟩
  apply Submodule.sum_mem
  intro β hβ
  obtain ⟨_, rfl⟩ := Finset.mem_filter.mp hβ
  obtain ⟨s, hs⟩ := Submodule.mem_span_singleton.mp (splitRhoAux_mem_span h T.card β)
  apply Submodule.mem_span_singleton.mpr
  exact ⟨s, by rw [splitRho, ← hs]; exact (restrict_smul b s β).symm⟩

/-- The leading sum on a scaled ray and the subsequent subtraction both preserve its line. -/
private lemma scaled_line (S : Finset E) (B : E → ℚ) (A : Submodule ℝ E) (b : Submodule ℝ A)
    {F : Type v} [NontriviallyNormedField F] {M : Type w} [Group M]
    {H : restrictedB S B A → Type x} [∀ β, Group (H β)]
    {V : ∀ β : restrictedB S B A, ordinaryRootsAt S B A β.val → Type y}
    [∀ β γ, NormedAddCommGroup (V β γ)] [∀ β γ, NormedSpace F (V β γ)]
    (D : ∀ β : restrictedB S B A, SplitRhoModel F M (H β) (ordinaryRootsAt S B A β.val) (V β))
    (u : M) (h : ∀ β γ, ∃ t : ℝ, ((D β).tests γ).coroot = t • γ.val) (δ : b) :
    ∃ s : ℝ, scaledRho S B A D u b δ = s • δ := by
  have hc : ∀ β ∈ restrictedB S B A, scaledLeading S B A D u β ∈ ℝ ∙ β := by
    intro β hβ
    rw [scaledLeading, dite_eq_left hβ]
    apply Submodule.sum_mem
    intro γ hγ
    obtain ⟨m, _, hm⟩ := (Finset.mem_filter.mp hγ).2
    exact Submodule.mem_span_singleton_trans (pole_line _ u (h ⟨β, hβ⟩) γ)
      (Submodule.mem_span_singleton.mpr ⟨(m : ℝ), hm.symm⟩)
  exact descend_line b hc δ

end Lines

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

private lemma centralizer_table {R T : Finset E} {a : Submodule ℝ E} {ρ : E → E}
    (hR : IsRootSet R) (ha : IsLeviSpace R a)
    (hr : ∀ L : Submodule ℝ E, L ≤ a → RootsOnAmbientRays R L T)
    (hρ : ∀ δ, ∃ s : ℝ, ρ δ = s • δ) (d : ∀ L : Submodule ℝ E, DecidableEq L) :
    (∀ L ∈ leviSpaces R a, ∀ H : regular R a, L.orthogonalProjectionOnto H.val.val ∈
      regularHeights (@Finset.erase _ (d L) (restrictedRoots L T) 0)) ∧
    ∃ r, IsCentralizerTable R a T ρ r ∧ ∀ L ∈ leviSpaces R a, r L L = 1 := by
  have row (L) (hl : L ∈ leviSpaces R a) :
      (∀ H : regular R a, L.orthogonalProjectionOnto H.val.val ∈
        regularHeights (@Finset.erase _ (spaceDecidableEq L) (restrictedRoots L T) 0)) ∧
      centralizerLeviValue R a L L T ρ = 1 ∧
      ∀ J ∈ leviSpaces R a, J ≤ L → centralizerLeviValue R a L J T ρ ∈ logFunctions R a := by
    have hc := centralizerGerm R a L T hR ha hl (hr L ((mem_leviSpaces_iff hR ha L).mp hl).1)
    obtain ⟨v, m, hv⟩ := hc.1
    obtain ⟨⟨q, hq⟩, he⟩ := hc.2 ρ (fun δ _ => hρ δ)
    obtain ⟨hreg, _, hd, hj⟩ := he q hq v m hv
    exact ⟨hreg, hd, fun J hJ h => (hj J hJ h).2⟩
  refine ⟨?_, ?_⟩
  · intro L hl
    rw [Subsingleton.elim (d L) (spaceDecidableEq L)]
    exact (row L hl).1
  let r : Submodule ℝ E → Submodule ℝ E → logFunctions R a := fun L J =>
    if h : L ∈ leviSpaces R a ∧ J ∈ leviSpaces R a ∧ J ≤ L then
      ⟨_, (row L h.1).2.2 J h.2.1 h.2.2⟩ else 0
  have ht : IsCentralizerTable R a T ρ r := by
    intro L hl J hj h
    simp only [r, dite_eq_left (show L ∈ leviSpaces R a ∧ J ∈ leviSpaces R a ∧ J ≤ L from
      ⟨hl, hj, h⟩)]
  exact ⟨r, ht, fun L hl => Subtype.ext ((ht L hl L hl le_rfl).trans (row L hl).2.1)⟩

/-- Scaled pole coefficients give the logarithmic chamber entries in MW V.6.2 (4). -/
theorem scaledCentralizerGerm (S : Finset E) (B : E → ℚ) (A : Submodule ℝ E)
    (b : Submodule ℝ A) (R : Finset b) (a : Submodule ℝ b) :
    ScaledCentralizerGermStatement.{u,v,w,x,y} S B A b R a := by
  intro hR ha hB U T h
  have hr := scaled_rays hB A b h
  refine ⟨hr, ?_⟩
  intro F _ M _ H _ V _ _ D u hd ρ
  have hρ := scaled_line S B A b D u hd
  exact ⟨hρ, centralizer_table hR ha hr hρ (fun _ => inferInstance)⟩

end Langlands.Stabilization.Local.WeightedReal.LogGerms
