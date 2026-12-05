import Langlands.Representation.Archimedean.GKHilbertIrreducibility
import Langlands.Representation.Archimedean.HilbertSubmoduleAction
import Langlands.Representation.Archimedean.UnitaryCommutant
import Langlands.Representation.Unitary.IrreducibleIntertwining
import Mathlib.GroupTheory.IndexNormal

/-! # Orthogonal restriction of a unitary representation to an index-two subgroup -/

noncomputable section

open scoped InnerProductSpace

set_option autoImplicit false
set_option maxHeartbeats 650000

namespace Langlands.Archimedean

open Langlands.Analysis

variable {G E : Type*} [Group G] [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  (π : G →* (E →L[ℂ] E)) (H : Subgroup G)

local notation "πH" => π.comp H.subtype
local notation "ρH" => ContinuousLinearMap.toLinearMapRingHom.toMonoidHom.comp πH

/-- Two closed irreducible orthogonal summands of the restricted action, exchanged by
points outside the subgroup. -/
structure UnitaryIndexTwoSplitting where
  summand : Submodule ℂ E
  irreducible_summand : IsIrreducibleSubrepresentation ρH summand
  irreducible_orthogonal : IsIrreducibleSubrepresentation ρH summandᗮ
  map_eq_orthogonal (r : G) (hr : r ∉ H) : summand.map (π r).toLinearMap = summandᗮ

/-- A closed irreducible invariant subspace carries a topologically irreducible bounded action. -/
theorem isTopologicallyIrreducible_invariantSubmodule
    (W : Submodule ℂ E) (hW : IsIrreducibleSubrepresentation ρH W) :
    IsTopologicallyIrreducible (invariantSubmoduleRepresentation πH W (fun g x => hW.2.2.1 g x x.2)) :=
  ⟨Submodule.nontrivial_iff_ne_bot.mpr hW.2.1,
    eq_bot_or_eq_top_of_isIrreducibleSubrepresentation ρH hW _ (fun _ _ => rfl)⟩

variable [CompleteSpace E]

omit [CompleteSpace E] in
private theorem scalar_eq_zero_or_one_of_idempotent
    (P : E →L[ℂ] E) (hP : P * P = P) {x : E} (hx : x ≠ 0) {c : ℂ}
    (hc : P x = c • x) : c = 0 ∨ c = 1 := by
  have h : c • (c • x) = c • x := by
    calc
      _ = P (P x) := by rw [hc, map_smul, hc]
      _ = P x := by rw [← mul_apply_eq_comp, hP]
      _ = _ := hc
  have hz : (c * (c - 1)) • x = 0 := by
    rw [mul_sub, mul_one, sub_smul, ← smul_smul, h, sub_self]
  exact (mul_eq_zero.mp ((smul_eq_zero.mp hz).resolve_right hx)).imp_right sub_eq_zero.mp

/-- Every proper nonzero closed invariant subspace of the restriction to an index-two
subgroup is sent to its orthogonal complement by points outside the subgroup. -/
theorem map_eq_orthogonal_of_index_two
    (hH : H.index = 2) (hπ : ∀ g x y, ⟪π g x, π g y⟫_ℂ = ⟪x, y⟫_ℂ)
    (hirr : IsTopologicallyIrreducible π) (W : Submodule ℂ E) (hW : IsClosed (W : Set E))
    (hstable : ∀ (g : H), ∀ x ∈ W, πH g x ∈ W) (h0 : W ≠ ⊥) (hT : W ≠ ⊤)
    (r : G) (hr : r ∉ H) : W.map (π r).toLinearMap = Wᗮ := by
  let : CompleteSpace W := hW.completeSpace_coe
  let P := W.starProjection
  let conjugate (g : G) (S : E →L[ℂ] E) := π g * S * π g⁻¹
  let Q := conjugate r P
  have hconj_mul (g k : G) (S : E →L[ℂ] E) :
      conjugate (g * k) S = conjugate g (conjugate k S) := by
    simp only [conjugate, map_mul, mul_inv_rev, mul_assoc]
  have hconj_mem (g : G) (hg : g ∈ H) : conjugate g P = P := by
    have hc : P * π g = π g * P := by
      apply ContinuousLinearMap.ext
      intro x
      exact starProjection_commutes_of_invariant πH W hW hstable (fun k => hπ k) ⟨g, hg⟩ x
    change π g * P * π g⁻¹ = P
    rw [← hc, mul_assoc, ← map_mul, mul_inv_cancel, map_one, mul_one]
  have hconj (g : G) : conjugate g (P + Q) = P + Q := by
    change π g * (P + Q) * π g⁻¹ = P + Q
    rw [mul_add, add_mul]
    change conjugate g P + conjugate g (conjugate r P) = P + Q
    rw [← hconj_mul]
    by_cases hg : g ∈ H
    · have hgr : r⁻¹ * g * r ∈ H := by
        simpa only [inv_inv] using (H.normal_of_index_eq_two hH).conj_mem g hg r⁻¹
      rw [hconj_mem g hg]
      have heq : g * r = r * (r⁻¹ * g * r) := by group
      rw [heq, hconj_mul, hconj_mem _ hgr]
    · have hg₁ : r⁻¹ * g ∈ H := (H.mul_mem_iff_of_index_two hH).mpr (by simpa [hg] using hr)
      have hg₂ : g * r ∈ H := (H.mul_mem_iff_of_index_two hH).mpr (by simp [hg, hr])
      have heq : g = r * (r⁻¹ * g) := by rw [mul_inv_cancel_left]
      rw [hconj_mem _ hg₂, heq, hconj_mul, hconj_mem _ hg₁, add_comm]
  have hcomm (g : G) : Commute (P + Q) (π g) := by
    have he := congrArg (fun T : E →L[ℂ] E => T * π g) (hconj g)
    change (π g * (P + Q) * π g⁻¹) * π g = (P + Q) * π g at he
    rw [mul_assoc (π g * (P + Q)), ← map_mul, inv_mul_cancel, map_one, mul_one] at he
    exact he.symm
  obtain ⟨c, hc⟩ := exists_eq_scalar_of_unitary_commute π hπ hirr (P + Q) hcomm
  have hcc (x : E) : P x + Q x = c • x := congrArg (fun S : E →L[ℂ] E => S x) hc
  have hQ : Q * Q = Q := by
    calc
      _ = π r * (P * (π r⁻¹ * π r) * P) * π r⁻¹ := by simp only [Q, conjugate, mul_assoc]
      _ = _ := by
        rw [← map_mul, inv_mul_cancel, map_one, mul_one, W.isIdempotentElem_starProjection.eq]
  obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h0
  obtain ⟨y, hy, hy0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (mt Submodule.orthogonal_eq_bot_iff.mp hT)
  have hx' : Q x = (c - 1) • x := by
    have h := hcc x
    change W.starProjection x + Q x = c • x at h
    rw [Submodule.starProjection_eq_self_iff.mpr hx] at h
    rw [sub_smul, one_smul, eq_sub_iff_add_eq, add_comm]
    exact h
  have hy' : Q y = c • y := by
    have h := hcc y
    change W.starProjection y + Q y = c • y at h
    rwa [(Submodule.starProjection_apply_eq_zero_iff (K := W)).mpr hy, zero_add] at h
  have hc₁ := scalar_eq_zero_or_one_of_idempotent Q hQ hx0 hx'
  have hc₂ := scalar_eq_zero_or_one_of_idempotent Q hQ hy0 hy'
  have hc1 : c = 1 := by
    rcases hc₂ with rfl | hc₂
    · norm_num at hc₁
    · exact hc₂
  have hproj : Q = Wᗮ.starProjection := by
    apply ContinuousLinearMap.ext
    intro z
    have hz : P z + Q z = z := by simpa only [hc1, one_smul] using hcc z
    exact add_left_cancel (hz.trans (W.starProjection_add_starProjection_orthogonal z).symm)
  have hRange : Q.range = W.map (π r).toLinearMap := by
    ext z
    constructor
    · rintro ⟨v, rfl⟩
      exact ⟨P (π r⁻¹ v), W.starProjection_apply_mem _, rfl⟩
    · rintro ⟨v, hv, rfl⟩
      refine ⟨π r v, ?_⟩
      have hinv : π r⁻¹ (π r v) = v := by
        change (π r⁻¹ * π r) v = v
        rw [← map_mul, inv_mul_cancel, map_one, one_apply_eq_self]
      change π r (W.starProjection (π r⁻¹ (π r v))) = π r v
      rw [hinv, Submodule.starProjection_eq_self_iff.mpr hv]
  rw [← hRange, hproj, Submodule.range_starProjection]

/-- The restriction to an index-two subgroup is irreducible or an orthogonal sum of two
closed irreducible subrepresentations. -/
theorem irreducible_or_unitaryIndexTwoSplitting
    (hH : H.index = 2) (hπ : ∀ g x y, ⟪π g x, π g y⟫_ℂ = ⟪x, y⟫_ℂ)
    (hirr : IsTopologicallyIrreducible π) :
    IsTopologicallyIrreducible πH ∨ Nonempty (UnitaryIndexTwoSplitting π H) := by
  classical
  by_cases h : IsTopologicallyIrreducible πH
  · exact Or.inl h
  right
  have hbad : ¬ ∀ W : Submodule ℂ E, IsClosed (W : Set E) →
      (∀ (g : H), ∀ x ∈ W, πH g x ∈ W) → W = ⊥ ∨ W = ⊤ :=
    fun hW => h ⟨hirr.1, hW⟩
  push Not at hbad
  obtain ⟨W, hW, hstable, h0, hT⟩ := hbad
  obtain ⟨r, hr, _⟩ := H.index_eq_two_iff_exists_notMem_and.mp hH
  have hmap (V : Submodule ℂ E) (hV : IsClosed (V : Set E))
      (hs : ∀ (g : H), ∀ x ∈ V, πH g x ∈ V) (hb : V ≠ ⊥) (ht : V ≠ ⊤) :
      V.map (π r).toLinearMap = Vᗮ :=
    map_eq_orthogonal_of_index_two π H hH hπ hirr V hV hs hb ht r hr
  have hirreducible (V : Submodule ℂ E) (hV : IsClosed (V : Set E))
      (hs : ∀ (g : H), ∀ x ∈ V, πH g x ∈ V) (hb : V ≠ ⊥) (ht : V ≠ ⊤) :
      IsIrreducibleSubrepresentation ρH V := by
    refine ⟨hV, hb, hs, fun X hXV hX hXs => ?_⟩
    by_cases hXb : X = ⊥
    · exact Or.inl hXb
    · right
      have hXt : X ≠ ⊤ := fun he => ht (top_le_iff.mp (he ▸ hXV))
      have hle : Xᗮ ≤ Vᗮ := by
        rw [← hmap X hX hXs hXb hXt, ← hmap V hV hs hb ht]
        exact Submodule.map_mono hXV
      let : CompleteSpace X := hX.completeSpace_coe
      exact le_antisymm hXV (Submodule.orthogonal_le_orthogonal_iff.mp hle)
  let : CompleteSpace W := hW.completeSpace_coe
  have hstable' (g : H) (x : E) (hx : x ∈ Wᗮ) : πH g x ∈ Wᗮ := by
    apply (Submodule.starProjection_apply_eq_zero_iff (K := W)).mp
    rw [starProjection_commutes_of_invariant πH W hW hstable (fun k => hπ k),
      (Submodule.starProjection_apply_eq_zero_iff (K := W)).mpr hx, map_zero]
  exact ⟨⟨W, hirreducible W hW hstable h0 hT,
    hirreducible Wᗮ W.isClosed_orthogonal hstable' (mt Submodule.orthogonal_eq_bot_iff.mp hT)
      (mt (Submodule.orthogonal_eq_top_iff (K := W)).mp h0),
    map_eq_orthogonal_of_index_two π H hH hπ hirr W hW hstable h0 hT⟩⟩

end Langlands.Archimedean
