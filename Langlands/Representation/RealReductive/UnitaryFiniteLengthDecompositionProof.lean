import Langlands.Representation.RealReductive.UnitaryFiniteLengthDecompositionStatement
import Langlands.Representation.RealReductive.AdmissibleFiniteVectorsSmoothProof
import Langlands.Representation.Unitary.DiscretePartCriteria
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule

/-!
# Finite orthogonal decomposition of an admissible unitary representation
-/

namespace Langlands.RealReductive

open Langlands.Analysis (IsIrreducibleSubrepresentation orthogonal_invariant)
open Langlands.Archimedean (GKStableSubspaces linearRepresentation)

universe u v w

/-- The descending chain condition on Harish-Chandra submodules yields a finite
orthogonal decomposition into closed irreducible invariant subspaces. -/
theorem unitaryFiniteLengthDecomposition : UnitaryFiniteLengthDecompositionStatement.{u, v, w} := by
  intro 𝔸 _ _ _ _ _ G _ _ _ R π ρ dπ hunit hadm hHC hlength
  classical
  let action := linearRepresentation π.action
  let ClosedInvariant := {V : Submodule ℂ π.Space //
    IsClosed (V : Set π.Space) ∧ ∀ (g : G), ∀ x ∈ V, action g x ∈ V}
  let ι := (harishChandraSpace R π.toFrechet).subtype
  let toHC (V : ClosedInvariant) : GKStableSubspaces ρ dπ :=
    ⟨V.val.comap ι, harishChandra_comap_invariant R π.toFrechet hHC V.val
      V.property.1 V.property.2⟩
  have recover (V : ClosedInvariant) : ((toHC V).val.map ι).topologicalClosure = V.val :=
    topologicalClosure_map_comap_harishChandraSpace hadm V.val V.property.1 V.property.2
  have toHC_strict : StrictMono toHC := by
    intro V W hVW
    apply lt_of_le_not_ge
    · exact Submodule.comap_mono (le_of_lt hVW)
    · intro hWV
      apply not_le_of_gt hVW
      change W.val ≤ V.val
      rw [← recover W, ← recover V]
      exact Submodule.topologicalClosure_mono (Submodule.map_mono hWV)
  have wf : WellFounded (α := ClosedInvariant) (· < ·) :=
    (InvImage.wf toHC hlength).mono fun _ _ h => toHC_strict h
  have preserveNorm (g : G) (x : π.Space) : ‖action g x‖ = ‖x‖ := by
    change ‖π.action g x‖ = ‖x‖
    rw [norm_eq_sqrt_re_inner (𝕜 := ℂ), hunit g x x, ← norm_eq_sqrt_re_inner (𝕜 := ℂ)]
  have decompose (V : ClosedInvariant) :
      ∃ (n : ℕ) (W : Fin n → Submodule ℂ π.Space),
        (∀ i, W i ≤ V.val) ∧ (∀ i, IsIrreducibleSubrepresentation action (W i)) ∧
        Pairwise (fun i j => W i ⟂ W j) ∧ (⨆ i, W i) = V.val := by
    induction V using wf.induction with
    | h V ih =>
      by_cases hV : V.val = ⊥
      · refine ⟨0, Fin.elim0, (fun i => i.elim0), (fun i => i.elim0), (fun i => i.elim0), ?_⟩
        simp [hV]
      obtain ⟨A, ⟨hAV, hA⟩, hmin⟩ :=
        wf.has_min {B : ClosedInvariant | B ≤ V ∧ B.val ≠ ⊥} ⟨V, le_rfl, hV⟩
      have hirrA : IsIrreducibleSubrepresentation action A.val := by
        refine ⟨A.property.1, hA, A.property.2, fun B hBA hclosed hinv => ?_⟩
        by_cases hB : B = ⊥
        · exact Or.inl hB
        · let B' : ClosedInvariant := ⟨B, hclosed, hinv⟩
          have hB'A : B' ≤ A := hBA
          have hEq : B' = A := by
            by_contra hne
            exact hmin B' ⟨hB'A.trans hAV, hB⟩ (lt_of_le_of_ne hB'A hne)
          exact Or.inr (congrArg Subtype.val hEq)
      let Z : ClosedInvariant := ⟨V.val ⊓ A.valᗮ,
        V.property.1.inter (Submodule.isClosed_orthogonal _),
        fun g x hx => ⟨V.property.2 g x hx.1,
          orthogonal_invariant preserveNorm A.property.2 g x hx.2⟩⟩
      have hZV : Z < V := by
        change V.val ⊓ A.valᗮ < V.val
        apply lt_of_le_not_ge inf_le_left
        intro hVZ
        have hAperp : A.val ≤ A.valᗮ :=
          ((show A.val ≤ V.val from hAV).trans hVZ).trans inf_le_right
        exact hA (le_bot_iff.mp
          ((le_inf le_rfl hAperp).trans A.val.inf_orthogonal_eq_bot.le))
      obtain ⟨n, W, hWZ, hirrW, horthW, hsumW⟩ := ih Z hZV
      have horthA (i : Fin n) : W i ⟂ A.val :=
        Submodule.isOrtho_iff_le.mpr ((hWZ i).trans inf_le_right)
      refine ⟨n + 1, Fin.cons A.val W, ?_, ?_, ?_, ?_⟩
      · intro i
        refine Fin.cases ?_ (fun j => ?_) i
        · simpa only [Fin.cons_zero] using (show A.val ≤ V.val from hAV)
        · simpa only [Fin.cons_succ] using (hWZ j).trans (inf_le_left : Z.val ≤ V.val)
      · intro i
        refine Fin.cases ?_ (fun j => ?_) i
        · simpa only [Fin.cons_zero] using hirrA
        · simpa only [Fin.cons_succ] using hirrW j
      · intro i j
        refine Fin.cases ?_ (fun i => ?_) i
        · refine Fin.cases (fun h => (h rfl).elim) (fun j _ => ?_) j
          simpa only [Fin.cons_zero, Fin.cons_succ] using (horthA j).symm
        · refine Fin.cases (fun _ => ?_) (fun j h => ?_) j
          · simpa only [Fin.cons_zero, Fin.cons_succ] using horthA i
          · simpa only [Fin.cons_succ] using horthW (fun hij => h (congrArg Fin.succ hij))
      · have hsum : (⨆ i, Fin.cons A.val W i) = A.val ⊔ ⨆ j, W j := by
          apply le_antisymm
          · apply iSup_le
            intro i
            refine Fin.cases ?_ (fun j => ?_) i
            · simpa only [Fin.cons_zero] using
                (le_sup_left : A.val ≤ A.val ⊔ ⨆ j, W j)
            · simpa only [Fin.cons_succ] using
                (le_iSup W j).trans (le_sup_right : (⨆ j, W j) ≤ A.val ⊔ ⨆ j, W j)
          · apply sup_le
            · simpa only [Fin.cons_zero] using le_iSup (Fin.cons A.val W) 0
            · exact iSup_le (fun j => by
                simpa only [Fin.cons_succ] using le_iSup (Fin.cons A.val W) j.succ)
        rw [hsum, hsumW]
        let : CompleteSpace A.val := A.property.1.completeSpace_coe
        simpa only [Z, inf_comm] using
          Submodule.sup_orthogonal_inf_of_hasOrthogonalProjection (show A.val ≤ V.val from hAV)
  let whole : ClosedInvariant := ⟨⊤, isClosed_univ, fun _ _ _ => Submodule.mem_top⟩
  obtain ⟨n, W, _, hirr, horth, hsum⟩ := decompose whole
  exact ⟨n, W, hirr, horth, hsum⟩

end Langlands.RealReductive
