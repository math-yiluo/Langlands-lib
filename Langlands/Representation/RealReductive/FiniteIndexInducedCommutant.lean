import Langlands.Representation.RealReductive.FiniteIndexInducedTrace

/-! # Irreducibility by disjointness for normal finite-index induction -/

noncomputable section
set_option autoImplicit false
open scoped InnerProductSpace
open Langlands.Archimedean

namespace Langlands.RealReductive

variable {G E : Type*} [Group G] [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  (H : Subgroup G) [H.Normal] [Fintype (G ⧸ H)] (π : H →* (E →L[ℂ] E))

local notation "Q" => G ⧸ H
local notation "P" => PiLp 2 (fun _ : Q => E)
local notation "σ" => finiteIndexInducedAction H π
local notation "i" => finiteIndexInducedIdentityInclusion H π
local notation "p" => Subtype.val (finiteIndexInducedIdentityEvaluation H π)

/-- Block in row `q` of the identity column, using the corrected inclusion. -/
def finiteIndexInducedColumn (T : P →L[ℂ] P) (q : Q) : E →L[ℂ] E :=
  (PiLp.proj 2 (fun _ : Q => E) q).comp (T.comp i)

theorem finiteIndexInducedColumn_intertwines (T : P →L[ℂ] P) (hT : ∀ g, Commute T (σ g))
    (q : Q) (h : H) (x : E) :
    finiteIndexInducedColumn H π T q (π h x) =
      π (MulAut.conjNormal q.out h) (finiteIndexInducedColumn H π T q x) := by
  change T (i (π h x)) q = π _ (T (i x) q)
  rw [← finiteIndexInducedIdentityInclusion_intertwines, ← mul_apply_eq_comp,
    (hT _).eq, mul_apply_eq_comp, finiteIndexInducedAction_apply_subgroup]

private theorem eq_smul_of_identity_column (T : P →L[ℂ] P) (hT : ∀ g, Commute T (σ g))
    {c : ℂ} (hc : ∀ x : E, T (i x) = c • i x) : T = c • ContinuousLinearMap.id ℂ P := by
  classical
  let A := ContinuousLinearMap.comp i p
  have hA := finiteIndexInducedIdentityProjection_commute H π
  have hsum : (∑ q : Q, quotientConjugate σ H A hA q) = ContinuousLinearMap.id ℂ P := by
    simpa only [finiteIndexConjugateSum, finsum_eq_sum_of_fintype] using
      finiteIndexInduced_sum_identityProjection H π
  apply ContinuousLinearMap.ext
  intro y
  change T y = c • y
  have hy : (∑ q : Q, quotientConjugate σ H A hA q y) = y := by
    rw [← sum_apply, hsum, ContinuousLinearMap.id_apply]
  rw [← hy, map_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [quotientConjugate_out, mul_apply_eq_comp, mul_apply_eq_comp,
    ← mul_apply_eq_comp T, (hT _).eq, mul_apply_eq_comp]
  change σ q.out (T (i _)) = c • σ q.out (i _)
  rw [hc, map_smul]

variable [CompleteSpace E]
  (hu : ∀ h x y, ⟪π h x, π h y⟫_ℂ = ⟪x, y⟫_ℂ)
  (hi : IsTopologicallyIrreducible π)
  (hd : ∀ g ∉ H, ∀ B : E →L[ℂ] E,
    (∀ (h : H) (x : E), B (π h x) = π (MulAut.conjNormal g h) (B x)) → B = 0)

include hu hi hd

theorem finiteIndexInduced_commutant_scalar (T : P →L[ℂ] P) (hT : ∀ g, Commute T (σ g)) :
    ∃ c : ℂ, T = c • ContinuousLinearMap.id ℂ P := by
  let B := ContinuousLinearMap.comp p (T.comp i)
  have hB (h : H) : Commute B (π h) := by
    apply ContinuousLinearMap.ext
    intro x
    change p (T (i (π h x))) = π h (p (T (i x)))
    rw [← finiteIndexInducedIdentityInclusion_intertwines, ← mul_apply_eq_comp,
      (hT _).eq, mul_apply_eq_comp]
    exact (finiteIndexInducedIdentityEvaluation H π).property h _
  obtain ⟨c,hc⟩ := exists_eq_scalar_of_unitary_commute π hu hi B hB
  refine ⟨c, eq_smul_of_identity_column H π T hT ?_⟩
  intro x
  have hproj : i (p (T (i x))) = c • i x := by
    change i (B x) = _
    rw [hc, smul_apply, ContinuousLinearMap.id_apply, map_smul]
  rw [← hproj]
  apply PiLp.ext
  intro q
  change T (i x) q = (ContinuousLinearMap.comp i p) (T (i x)) q
  rw [finiteIndexInducedIdentityProjection_apply]
  split_ifs with hq
  · rfl
  · have hout : q.out ∉ H := fun h => hq ((QuotientGroup.out_eq' q).symm.trans
      ((QuotientGroup.eq_one_iff _).mpr h))
    exact DFunLike.congr_fun (hd q.out hout _ (finiteIndexInducedColumn_intertwines H π T hT q)) x

theorem isTopologicallyIrreducible_finiteIndexInducedAction :
    IsTopologicallyIrreducible σ := by
  have : Nontrivial E := hi.1
  refine ⟨?_, ?_⟩
  · have hleft : Function.LeftInverse (fun z : P => p z) (fun x : E => i x) :=
      finiteIndexInducedIdentityEvaluation_inclusion H π
    exact hleft.injective.nontrivial
  intro W hW hw
  let : CompleteSpace W := hW.completeSpace_coe
  have hcomm (g : G) : Commute W.starProjection (σ g) := by
    apply ContinuousLinearMap.ext
    intro v
    change W.starProjection (σ g v) = σ g (W.starProjection v)
    apply W.eq_starProjection_of_mem_of_inner_eq_zero (hw g _ (W.starProjection_apply_mem _))
    intro w hw'
    have he : σ g (σ g⁻¹ w) = w := by
      rw [← mul_apply_eq_comp, ← map_mul, mul_inv_cancel, map_one, one_apply_eq_self]
    rw [← map_sub, ← he, inner_finiteIndexInducedAction H π hu]
    exact W.starProjection_inner_eq_zero _ _ (hw g⁻¹ w hw')
  obtain ⟨c,hc⟩ := finiteIndexInduced_commutant_scalar H π hu hi hd W.starProjection hcomm
  by_cases h : W = ⊥
  · exact Or.inl h
  obtain ⟨v,hv,hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h
  have hcv := W.starProjection_eq_self_iff.mpr hv
  rw [hc, smul_apply, ContinuousLinearMap.id_apply] at hcv
  have he : c = 1 := (smul_left_injective ℂ hne) (hcv.trans (one_smul ℂ v).symm)
  right
  refine Submodule.eq_top_iff'.mpr fun y => W.starProjection_eq_self_iff.mp ?_
  rw [hc, he, one_smul, ContinuousLinearMap.id_apply]

end Langlands.RealReductive
