import Langlands.TraceFormula.TwistedDiscrete.FixedSpectrum
import Langlands.TraceFormula.TwistedDiscrete.SelectedProfileSpan
import Langlands.TraceFormula.TwistedDiscrete.IsotypicDecompositionProof

/-! # Finite spectral windows detecting compact profiles -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj InnerProductSpace
open Langlands.Analysis Langlands.Global Langlands.Global.AdelicGroupPoints
open Langlands.GroupScheme Langlands.Global.InfiniteAdelicGroupPoints
open Langlands.TraceFormula Langlands.TraceFormula.TwistedDiscrete
open Langlands.TraceFormula.TwistedDiscrete.NormalizedDiscrete

namespace Langlands.Endoscopy.GlobalPacket.Exhaustion.Selected

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

section
variable {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffine G.X.left] {d n : ℕ} {hs : SmoothOfRelativeDimension d G.X.hom}
  {X : Fin n → smoothModel F d} {ρ : Representation ℂ (AdelicGroupPoints F G) E}
  {D : Submodule ℂ E} {K : Subgroup (AdelicGroupPoints F G)}
  (P : FixedSpectrum hs X ρ D K) (L : ℝ)

/-- The algebraic sum of all blocks within the bound. -/
def window : Submodule ℂ E := ⨆ s : {s : ℂ // ‖s‖ ≤ L ∧ P.block s ≠ ⊥}, P.block s.val

theorem block_le_window {s : ℂ} (hs : ‖s‖ ≤ L) : P.block s ≤ window P L := by
  by_cases he : P.block s = ⊥
  · exact he.le.trans bot_le
  exact le_iSup (fun u : {s : ℂ // ‖s‖ ≤ L ∧ P.block s ≠ ⊥} => P.block u.val) ⟨s,hs,he⟩

theorem finite_window (hL : 1 ≤ L) : FiniteDimensional ℂ (window P L) := by
  classical
  let S := {s : ℂ | ‖s‖ ≤ L ∧ P.block s ≠ ⊥}
  have hfin : S.Finite := by
    by_contra hn
    have : Infinite S := Set.infinite_coe_iff.mpr hn
    obtain ⟨m,hm⟩ := exists_nat_gt (P.C * (1 + L) ^ P.b)
    obtain ⟨t,ht⟩ := Finset.exists_card_eq (α := S) m
    let u : Finset ℂ := t.image Subtype.val
    have hu : ∀ s ∈ u, s ∈ S := by
      intro s h
      obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp h
      exact x.property
    apply hm.not_ge
    calc
      (m : ℝ) = ∑ _ ∈ u, (1 : ℝ) := by simp [u,Finset.card_image_of_injective _ Subtype.val_injective,ht]
      _ ≤ ∑ s ∈ u, (Module.finrank ℂ (P.block s) : ℝ) := by
        refine Finset.sum_le_sum fun s hs => ?_
        have := P.finite s
        have : Nontrivial (P.block s) := Submodule.nontrivial_iff_ne_bot.mpr (hu s hs).2
        exact_mod_cast Nat.succ_le_of_lt (Module.finrank_pos (R := ℂ) (M := P.block s))
      _ ≤ _ := P.counting.count _ (by linarith) _ (fun s hs => add_le_add le_rfl (hu s hs).1)
  have : Finite S := hfin
  let : ∀ s : S, FiniteDimensional ℂ (P.block s.val) := fun s => P.finite _
  exact Submodule.finiteDimensional_iSup (fun s : S => P.block s.val)
end

variable [CompleteSpace E] {G : Type*} [Group G] {ρ : Representation ℂ G E}
    {hρ : ∀ g x, ‖ρ g x‖ = ‖x‖} (S : Set (isotypicParts ρ hρ)) (P U : Submodule ℂ E)

/-- In each selected copy every nonzero profile vector pairs nontrivially
with a vector in the same copy belonging to a common subspace. -/
def Detects : Prop :=
  ∀ (V : Submodule ℂ E) (hV : IsIrreducibleSubrepresentation ρ V),
    (⟨isotypicPart ρ hρ V,V,hV,rfl⟩ : isotypicParts ρ hρ) ∈ S →
    ∀ w ∈ V, w ∈ P → w ≠ 0 → ∃ y ∈ V, y ∈ U ∧ ⟪y,w⟫_ℂ ≠ 0

variable {S P U}

/-- Detection on all copies implies finite dimension on the selected closed
sum. The profile subspace itself need not be closed. -/
theorem Detects.finite [FiniteDimensional ℂ U] (h : Detects S P U)
    (stable : ∀ (V : Submodule ℂ E) [V.HasOrthogonalProjection],
      IsIrreducibleSubrepresentation ρ V → ∀ w ∈ P, V.starProjection w ∈ P) :
    FiniteDimensional ℂ ↥(SelectedTrace.space S ⊓ P) := by
  let M := SelectedTrace.space S ⊓ P
  let T : M →ₗ[ℂ] U := U.orthogonalProjectionOnto.toLinearMap.comp M.subtype
  refine FiniteDimensional.of_injective T ((injective_iff_map_eq_zero T).mpr ?_)
  intro w hw
  have hu : w.val ∈ Uᗮ := Submodule.orthogonalProjectionOnto_eq_zero_iff.mp hw
  have ho : SelectedTrace.space S ≤ (ℂ ∙ w.val)ᗮ := by
    refine Submodule.topologicalClosure_minimal _ (iSup_le fun p => ?_)
      (Submodule.isClosed_orthogonal _)
    obtain ⟨V,hV,he⟩ := p.val.property
    rw [← he]
    refine Submodule.topologicalClosure_minimal _ (sSup_le fun W hW => ?_)
      (Submodule.isClosed_orthogonal _)
    have irr := (isIrreducibleInvariantSubspace_boundedAction_iff hρ).mp hW.1
    have eq : (⟨isotypicPart ρ hρ W,W,irr,rfl⟩ : isotypicParts ρ hρ) = p.val :=
      Subtype.ext (((isotypicPart_eq_iff hρ hV irr).mpr hW).symm.trans he)
    have : CompleteSpace W := irr.1.completeSpace_coe
    have hz : W.starProjection w.val = 0 := by
      by_contra hn
      obtain ⟨y,hy,hU,hne⟩ := h W irr (eq.symm ▸ p.property) _ (W.starProjection_apply_mem _)
        (stable W irr _ w.property.2) hn
      have heq := W.starProjection_inner_eq_zero w.val y hy
      rw [inner_sub_left, (U.mem_orthogonal' _).mp hu y hU, zero_sub, neg_eq_zero] at heq
      exact hne (inner_eq_zero_symm.mp heq)
    intro y hy
    rw [Submodule.mem_orthogonal_singleton_iff_inner_right]
    simpa [hz] using W.starProjection_inner_eq_zero w.val y hy
  exact Subtype.ext (inner_self_eq_zero.mp
    (Submodule.mem_orthogonal_singleton_iff_inner_right.mp (ho w.property.1)))

end Langlands.Endoscopy.GlobalPacket.Exhaustion.Selected
