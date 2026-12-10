import Langlands.Representation.Archimedean.FiniteIndexHilbertInduction
import Langlands.Representation.Archimedean.GKHilbertIrreducibility
import Langlands.Representation.Archimedean.HilbertIntertwinerEvaluation
import Langlands.Representation.Archimedean.HilbertSubmoduleAction
import Langlands.Representation.Archimedean.UnitaryCommutant
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.GroupTheory.GroupAction.ConjAct

/-! # An irreducible constituent of finite-index Hilbert induction -/

noncomputable section

open Filter
open scoped Topology InnerProductSpace

set_option autoImplicit false

namespace Langlands.Archimedean

open Langlands.Analysis.Meromorphic (piInclude)

variable {G E : Type*} [Group G] [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  (H : Subgroup G) [H.Normal] [Fintype (G ⧸ H)] (π : H →* (E →L[ℂ] E))

local notation "Q" => G ⧸ H
local notation "P" => PiLp 2 (fun _ : Q => E)
local notation "σ" => finiteIndexInducedAction H π

/-- On the inducing subgroup, the action in each coordinate is conjugation by its representative. -/
theorem finiteIndexInducedAction_apply_subgroup (h : H) (x : P) (q : Q) :
    σ (h : G) x q = π (MulAut.conjNormal q.out h) (x q) := by
  have hq : QuotientGroup.mk' H (h : G) = 1 := (QuotientGroup.eq_one_iff _).mpr h.property
  have hc : finiteIndexInductionCocycle H q (h : G) = MulAut.conjNormal q.out h := by
    apply Subtype.ext
    rw [coe_finiteIndexInductionCocycle_subgroup, MulAut.conjNormal_apply]
  rw [finiteIndexInducedAction_apply, hc, hq, mul_one]

variable [CompleteSpace E]

/-- For an operator commuting with the subgroup action, its norm is bounded
by its values at the copies of a unit inducing vector in the coset coordinates. -/
private theorem norm_le_sum_norm_include_of_commute [DecidableEq (G ⧸ H)]
    (hunit : ∀ (h : H) (x y : E), ⟪π h x, π h y⟫_ℂ = ⟪x, y⟫_ℂ)
    (hirr : IsTopologicallyIrreducible π) (e : E) (he : ‖e‖ = 1)
    (A : P →L[ℂ] P) (hA : ∀ (h : H) (x : P), A (σ (h : G) x) = σ (h : G) (A x)) :
    ‖A‖ ≤ ∑ q : Q, ‖A (piInclude (Fib := fun _ : Q => E) q e)‖ := by
  let includeCoordinate (q : Q) : E →L[ℂ] P := piInclude (Fib := fun _ : Q => E) q
  let πq (q : Q) := π.comp (MulAut.conjNormal q.out).toMonoidHom
  let σH := (σ).comp H.subtype
  have hnorm (q : Q) :
      ‖A.comp (includeCoordinate q)‖ = ‖A (includeCoordinate q e)‖ := by
    have hunitq (h : H) (x y : E) : ⟪πq q h x, πq q h y⟫_ℂ = ⟪x, y⟫_ℂ :=
      hunit _ _ _
    have hirrq : IsTopologicallyIrreducible (πq q) := by
      refine ⟨hirr.1, fun W hW hstable => hirr.2 W hW ?_⟩
      intro h x hx
      obtain ⟨k, rfl⟩ := (MulAut.conjNormal q.out : MulAut H).surjective h
      exact hstable k x hx
    let T : boundedIntertwiners (πq q) σH :=
      ⟨A.comp (includeCoordinate q), fun h x => by
        change A (includeCoordinate q (πq q h x)) = σ (h : G) (A (includeCoordinate q x))
        rw [← hA]
        congr 1
        ext r
        rw [finiteIndexInducedAction_apply_subgroup]
        by_cases hr : q = r
        · subst r
          simp [includeCoordinate, piInclude, πq]
        · simp [includeCoordinate, piInclude, Ne.symm hr]⟩
    have hscalar (B : boundedIntertwiners (πq q) (πq q)) :
        ∃ c : ℂ, B.val = c • ContinuousLinearMap.id ℂ E :=
      exists_eq_scalar_of_unitary_commute _ hunitq hirrq B.val
        (fun h => ContinuousLinearMap.ext fun x => B.property h x)
    exact ((boundedIntertwinerEvaluationIsometry _ _ hunitq
      (fun h => inner_finiteIndexInducedAction H π hunit (h : G)) hscalar e he).norm_map T).symm
  change ‖A‖ ≤ ∑ q, ‖A (includeCoordinate q e)‖
  apply A.opNorm_le_bound (Finset.sum_nonneg fun _ _ => norm_nonneg _)
  intro x
  have hsum : ∑ q : Q, includeCoordinate q (x q) = x := by
    ext r
    simp [includeCoordinate, piInclude]
  calc
    ‖A x‖ = ‖∑ q : Q, A (includeCoordinate q (x q))‖ := by rw [← map_sum, hsum]
    _ ≤ ∑ q : Q, ‖A (includeCoordinate q (x q))‖ := norm_sum_le _ _
    _ ≤ ∑ q : Q, ‖A (includeCoordinate q e)‖ * ‖x‖ := by
      refine Finset.sum_le_sum fun q _ => ?_
      rw [← hnorm q]
      exact ((A.comp (includeCoordinate q)).le_opNorm (x q)).trans
        (mul_le_mul_of_nonneg_left (PiLp.norm_apply_le x q) (norm_nonneg _))
    _ = (∑ q : Q, ‖A (includeCoordinate q e)‖) * ‖x‖ := (Finset.sum_mul ..).symm

/-- The restriction of a finite-index induced action to the inducing subgroup has
no infinite strictly increasing sequence of closed invariant subspaces. -/
theorem not_strictMono_restrict_finiteIndexInducedAction
    (hunit : ∀ (h : H) (x y : E), ⟪π h x, π h y⟫_ℂ = ⟪x, y⟫_ℂ)
    (hirr : IsTopologicallyIrreducible π)
    (W : ℕ → Submodule ℂ P) (hclosed : ∀ n, IsClosed (W n : Set P))
    (hstable : ∀ n (h : H) x, x ∈ W n → σ (h : G) x ∈ W n) :
    ¬ StrictMono W := by
  classical
  let : Nontrivial E := hirr.1
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  let e : E := ((‖v‖ : ℂ)⁻¹) • v
  have he : ‖e‖ = 1 := norm_smul_inv_norm hv
  intro hmono
  let (n : ℕ) : CompleteSpace (W n) := (hclosed n).completeSpace_coe
  let T (n : ℕ) : P →L[ℂ] P := (W (n + 1)).starProjection - (W n).starProjection
  have hT (n : ℕ) (h : H) (x : P) : T n (σ (h : G) x) = σ (h : G) (T n x) := by
    let σH := (σ).comp H.subtype
    have hunitH (g : H) (x y : P) : ⟪σH g x, σH g y⟫_ℂ = ⟪x, y⟫_ℂ :=
      inner_finiteIndexInducedAction H π hunit g x y
    change (W (n + 1)).starProjection (σ (h : G) x) - (W n).starProjection (σ (h : G) x) = _
    change (W (n + 1)).starProjection (σH h x) - (W n).starProjection (σH h x) =
      σH h (T n x)
    rw [starProjection_commutes_of_invariant σH _ (hclosed (n + 1)) (hstable (n + 1)) hunitH,
      starProjection_commutes_of_invariant σH _ (hclosed n) (hstable n) hunitH, ← map_sub]
    rfl
  have hpoint (x : P) : Tendsto (fun n => T n x) atTop (𝓝 0) := by
    have hlim := Submodule.starProjection_tendsto_closure_iSup W hmono.monotone x
    simpa only [T, sub_apply, Function.comp_def, sub_self] using
      (hlim.comp (tendsto_add_atTop_nat 1)).sub hlim
  let u (q : Q) : P := piInclude (Fib := fun _ : Q => E) q e
  have hnormLimit (q : Q) : Tendsto (fun n => ‖T n (u q)‖) atTop (𝓝 (0 : ℝ)) := by
    simpa only [norm_zero] using (hpoint (u q)).norm
  have hsum : Tendsto (fun n => ∑ q : Q, ‖T n (u q)‖) atTop (𝓝 0) := by
    simpa only [Finset.sum_const_zero] using tendsto_finsetSum Finset.univ (fun q _ => hnormLimit q)
  obtain ⟨n, hn⟩ := (hsum.eventually_lt_const zero_lt_one).exists
  have hnorm : ‖T n‖ < 1 :=
    (norm_le_sum_norm_include_of_commute H π hunit hirr e he (T n) (hT n)).trans_lt hn
  obtain ⟨x, hx, hxn⟩ := IsConcreteLE.exists_of_lt (hmono (Nat.lt_succ_self n))
  let y := x - (W n).starProjection x
  have hy : y ∈ W (n + 1) :=
    (W (n + 1)).sub_mem hx (hmono.monotone (Nat.le_succ n) ((W n).starProjection_apply_mem x))
  have hyo : y ∈ (W n)ᗮ := (W n).sub_starProjection_mem_orthogonal x
  have hyne : y ≠ 0 := fun hy0 => hxn (by
    rw [show x = (W n).starProjection x from sub_eq_zero.mp hy0]
    exact (W n).starProjection_apply_mem _)
  have hTy : T n y = y := by
    change (W (n + 1)).starProjection y - (W n).starProjection y = y
    rw [Submodule.starProjection_eq_self_iff.mpr hy,
      ((W n).starProjection_apply_eq_zero_iff).mpr hyo, sub_zero]
  have hle := (T n).le_opNorm y
  rw [hTy] at hle
  exact (not_le_of_gt (by
    simpa only [one_mul] using mul_lt_mul_of_pos_right hnorm (norm_pos_iff.mpr hyne))) hle

/-- The finite-index induced action has no infinite strictly increasing sequence
of closed invariant subspaces. -/
theorem not_strictMono_finiteIndexInducedAction
    (hunit : ∀ (h : H) (x y : E), ⟪π h x, π h y⟫_ℂ = ⟪x, y⟫_ℂ)
    (hirr : IsTopologicallyIrreducible π)
    (W : ℕ → Submodule ℂ P) (hclosed : ∀ n, IsClosed (W n : Set P))
    (hstable : ∀ n g x, x ∈ W n → σ g x ∈ W n) :
    ¬ StrictMono W :=
  not_strictMono_restrict_finiteIndexInducedAction H π hunit hirr W hclosed
    (fun n h => hstable n h)

/-- Inducing an irreducible unitary representation along a normal subgroup of
finite index yields a closed irreducible constituent. -/
theorem exists_irreducible_finiteIndexInducedAction
    (hunit : ∀ (h : H) (x y : E), ⟪π h x, π h y⟫_ℂ = ⟪x, y⟫_ℂ)
    (hirr : IsTopologicallyIrreducible π) :
    ∃ (M : Submodule ℂ P) (_ : IsClosed (M : Set P))
      (hM : ∀ (g : G) (x : M), σ g x ∈ M),
      IsTopologicallyIrreducible (invariantSubmoduleRepresentation σ M hM) := by
  classical
  let : Nontrivial E := hirr.1
  let A (M : Submodule ℂ P) : Prop :=
    M ≠ ⊥ ∧ IsClosed (M : Set P) ∧ ∀ g x, x ∈ M → σ g x ∈ M
  have hmin : ∃ M, A M ∧ ∀ N, A N → N ≤ M → M ≤ N := by
    by_contra! h
    have hstep (M : {M // A M}) : ∃ N : {M // A M}, (N : Submodule ℂ P) < M := by
      obtain ⟨N, hN, hle, hnot⟩ := h M M.property
      exact ⟨⟨N, hN⟩, lt_of_le_not_ge hle hnot⟩
    choose next hnext using hstep
    let M : ℕ → {M // A M} :=
      Nat.rec ⟨⊤, top_ne_bot, by simp, fun _ _ _ => Submodule.mem_top⟩ (fun _ x => next x)
    let C (n : ℕ) : Submodule ℂ P := (M n).val
    let W (n : ℕ) := (C n)ᗮ
    have hlt (n : ℕ) : C (n + 1) < C n := hnext (M n)
    have hCclosed (n : ℕ) : IsClosed (C n : Set P) := (M n).property.2.1
    have hstable (n : ℕ) (g : G) (x : P) (hx : x ∈ W n) : σ g x ∈ W n := by
      let : CompleteSpace (C n) := (hCclosed n).completeSpace_coe
      have hx0 := ((C n).starProjection_apply_eq_zero_iff).mpr hx
      change σ g x ∈ (C n)ᗮ
      rw [← (C n).starProjection_apply_eq_zero_iff,
        starProjection_commutes_of_invariant σ (C n) (hCclosed n) (M n).property.2.2
          (inner_finiteIndexInducedAction H π hunit), hx0, map_zero]
    refine not_strictMono_finiteIndexInducedAction H π hunit hirr W
      (fun n => (C n).isClosed_orthogonal) hstable (strictMono_nat_of_lt_succ fun n => ?_)
    refine lt_of_le_of_ne (Submodule.orthogonal_le (hlt n).le) fun heq => (hlt n).ne ?_
    have hback (j : ℕ) : (W j)ᗮ = C j := by
      change (C j)ᗮᗮ = C j
      rw [Submodule.orthogonal_orthogonal_eq_closure, (hCclosed j).submodule_topologicalClosure_eq]
    rw [← hback (n + 1), ← hback n, heq]
  obtain ⟨M, ⟨hne, hclosed, hstable⟩, hminimal⟩ := hmin
  have hM (g : G) (x : M) : σ g x ∈ M := hstable g x x.property
  refine ⟨M, hclosed, hM, Submodule.nontrivial_iff_ne_bot.mpr hne, ?_⟩
  intro N hN hNstable
  let U := N.map M.subtype
  have hUle : U ≤ M := Submodule.map_subtype_le _ _
  have hUclosed : IsClosed (U : Set P) :=
    hclosed.isClosedEmbedding_subtypeVal.isClosedMap _ hN
  have hUstable : ∀ g x, x ∈ U → σ g x ∈ U := by
    rintro g _ ⟨x, hx, rfl⟩
    exact ⟨_, hNstable g x hx, rfl⟩
  have hinj := Submodule.map_injective_of_injective M.injective_subtype
  by_cases hU : U = ⊥
  · exact Or.inl (hinj (by simpa only [Submodule.map_bot] using hU))
  · have heq : U = M := le_antisymm hUle (hminimal U ⟨hU, hUclosed, hUstable⟩ hUle)
    exact Or.inr (hinj (by simpa only [Submodule.map_top, Submodule.range_subtype] using heq))

end Langlands.Archimedean
