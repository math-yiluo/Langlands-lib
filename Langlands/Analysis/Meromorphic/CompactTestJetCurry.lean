import Langlands.Analysis.Meromorphic.NestedCompactTestJetSlice
import Mathlib.Analysis.Normed.Operator.Banach

/-! # Currying finite jets on a product of compact supports -/

noncomputable section

open Set TopologicalSpace
open scoped ContDiff Distributions

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 120000

namespace Langlands.Analysis

private theorem exists_continuousLinearMap_of_separating_evaluations
    {E N D I : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup N] [NormedSpace ℂ N] [CompleteSpace N]
    [NormedAddCommGroup D] [NormedSpace ℂ D]
    (e : I → E →L[ℂ] D) (e' : I → N →L[ℂ] D)
    (hexists : ∀ j, ∃ J, ∀ p, e' p J = e p j)
    (hext : ∀ J J', (∀ p, e' p J = e' p J') → J = J') :
    ∃ C : E →L[ℂ] N, ∀ j p, e' p (C j) = e p j := by
  choose curry hcurry using hexists
  let L : E →ₗ[ℂ] N :=
    { toFun := curry
      map_add' := fun j k => hext _ _ fun p => by simp only [map_add, hcurry]
      map_smul' := fun c j => hext _ _ fun p => by
        simp only [RingHom.id_apply, map_smul, hcurry] }
  have hL (j : E) (p : I) : e' p (L j) = e p j := hcurry j p
  have hgraph : (L.graph : Set (E × N)) =
      ⋂ p : I, {z : E × N | e' p z.2 = e p z.1} := by
    ext ⟨j, J⟩
    simp only [SetLike.mem_coe, LinearMap.mem_graph_iff, mem_iInter, mem_ofPred_eq]
    constructor
    · intro h p
      rw [h, hL]
    · intro h
      exact hext J (L j) fun p => (h p).trans (hL j p).symm
  have hclosed : IsClosed (L.graph : Set (E × N)) := by
    rw [hgraph]
    exact isClosed_iInter fun p => isClosed_eq ((e' p).continuous.comp continuous_snd)
      ((e p).continuous.comp continuous_fst)
  exact ⟨ContinuousLinearMap.ofIsClosedGraph hclosed, hL⟩

variable {W X F : Type*}
  [NormedAddCommGroup W] [NormedSpace ℝ W]
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F]
  [SMulCommClass ℝ ℂ F] [IsScalarTower ℝ ℂ F] [CompleteSpace F]

/-- A joint jet of order `m + n` curries to an order `m` jet valued in order `n`
jets, preserving point values. -/
def HasCompactTestJetCurry (KW : Compacts W) (KX : Compacts X) (m n : ℕ) : Prop :=
  ∃ L : compactTestJetSpace (F := F) (KW ×ˢ KX) (m + n) →L[ℂ]
      compactTestJetSpace (F := compactTestJetSpace (F := F) KX n) KW m,
    ∀ j p, nestedCompactTestJetEval (F := F) KW KX m n p (L j) =
      compactTestJetEval (KW ×ˢ KX) (m + n) p j

theorem hasCompactTestJetCurry (KW : Compacts W) (KX : Compacts X) (m n : ℕ) :
    HasCompactTestJetCurry (F := F) KW KX m n := by
  let E := compactTestJetSpace (F := F) (KW ×ˢ KX) (m + n)
  let N := compactTestJetSpace (F := compactTestJetSpace (F := F) KX n) KW m
  let e (p : W × X) : E →L[ℂ] F := compactTestJetEval (KW ×ˢ KX) (m + n) p
  let e' (p : W × X) : N →L[ℂ] F := nestedCompactTestJetEval KW KX m n p
  have hrepr (j : E) : ∃ J : N, ∀ p, e' p J = e p j := by
    obtain ⟨f, hf⟩ := j.property
    obtain rfl : compactTestJet (KW ×ˢ KX) (m + n) f = j := Subtype.ext hf
    have hf' : ContDiffOn ℝ (m + n : ℕ) f ((univ : Set W) ×ˢ univ) := f.contDiff.contDiffOn
    have hX : ∀ w ∈ (univ : Set W), EqOn (fun x => f (w, x)) 0 (KX : Set X)ᶜ := by
      intro w _ x hx
      exact f.zero_on_compl (by
        rw [Compacts.coe_prod]
        exact fun h => hx h.2)
    have hn : ContDiffOn ℝ (n : ℕ) f ((univ : Set W) ×ˢ univ) :=
      hf'.of_le (by exact_mod_cast Nat.le_add_left n m)
    let g := compactTestJetSliceFinite KX n hn hX
    have hg : ContDiff ℝ m g := contDiffOn_univ.mp
      (contDiffOn_compactTestJetSliceFinite KX m n isOpen_univ hf' hX)
    have hW : EqOn g 0 (KW : Set W)ᶜ := by
      intro w hw
      apply compactTestJetEval_separates KX n
      intro x
      change compactTestJetEval KX n x (g w) = compactTestJetEval KX n x 0
      rw [map_zero, compactTestJetEval_sliceFinite _ _ _ _ (mem_univ w)]
      exact f.zero_on_compl (by
        rw [Compacts.coe_prod]
        exact fun h => hw h.1)
    refine ⟨compactTestJet KW m ⟨g, hg, hW⟩, ?_⟩
    intro p
    change compactTestJetEval KX n p.2
        (compactTestJetEval KW m p.1 (compactTestJet KW m ⟨g, hg, hW⟩)) =
      compactTestJetEval (KW ×ˢ KX) (m + n) p (compactTestJet (KW ×ˢ KX) (m + n) f)
    rw [compactTestJetEval_apply, compactTestJetEval_apply]
    exact compactTestJetEval_sliceFinite KX n hn hX (mem_univ p.1) p.2
  have hext (J L : N) (h : ∀ p, e' p J = e' p L) : J = L :=
    nestedCompactTestJetEval_separates (F := F) KW KX m n J L h
  exact exists_continuousLinearMap_of_separating_evaluations
    (E := ↥E) (N := ↥N) e e' hrepr hext

end Langlands.Analysis
