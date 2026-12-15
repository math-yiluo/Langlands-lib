import Langlands.Representation.RealReductive.FiniteIndexInternalSumTrace
import Langlands.Representation.Archimedean.FiniteIndexInductionOriginalConstituent

/-! # Recovery of the trace by compression in finite-index induction -/

noncomputable section
set_option autoImplicit false
open scoped Classical
open Langlands.Archimedean Langlands.Analysis.OperatorIdeals
open Langlands.Analysis.Meromorphic (piInclude)
namespace Langlands.RealReductive

variable {G E : Type*} [Group G] [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [CompleteSpace E] (H : Subgroup G) [H.Normal] [Fintype (G ⧸ H)]
  (π : H →* (E →L[ℂ] E))

local notation "Q" => G ⧸ H
local notation "P" => PiLp 2 (fun _ : Q => E)
local notation "σ" => finiteIndexInducedAction H π

/-- The chosen representative of the identity coset as a subgroup element. -/
def finiteIndexIdentityRepresentative : H :=
  (⟨(1 : Q).out, (QuotientGroup.eq_one_iff _).mp (QuotientGroup.out_eq' _)⟩ : H)
local notation "a₀" => finiteIndexIdentityRepresentative H
local notation "p" => Subtype.val (finiteIndexInducedIdentityEvaluation H π)

/-- Inclusion in the identity coordinate corrected by the action of the chosen representative. -/
def finiteIndexInducedIdentityInclusion : E →L[ℂ] P :=
  (piInclude (Fib := fun _ : Q => E) (1 : Q)).comp (π a₀)

local notation "i" => finiteIndexInducedIdentityInclusion H π
local notation "A" => ContinuousLinearMap.comp i p

omit [CompleteSpace E] [Fintype (G ⧸ H)] in
theorem finiteIndexInducedIdentityInclusion_apply (x : E) (q : Q) :
    i x q = if q = 1 then π a₀ x else 0 := by
  by_cases h : q = 1
  · subst q; simp [finiteIndexInducedIdentityInclusion, piInclude]
  · simp [finiteIndexInducedIdentityInclusion, piInclude, h]

omit [CompleteSpace E] in
theorem finiteIndexInducedIdentityEvaluation_inclusion (x : E) : p (i x) = x := by
  change π (a₀)⁻¹ (i x (1 : Q)) = x
  rw [finiteIndexInducedIdentityInclusion_apply, ite_eq_left rfl, ← mul_apply_eq_comp, ← map_mul,
    inv_mul_cancel, map_one, one_apply_eq_self]

omit [CompleteSpace E] in
theorem finiteIndexInducedIdentityInclusion_intertwines (h : H) (x : E) :
    σ (h : G) (i x) = i (π h x) := by
  ext q
  rw [finiteIndexInducedAction_apply_subgroup, finiteIndexInducedIdentityInclusion_apply,
    finiteIndexInducedIdentityInclusion_apply]
  split_ifs with he
  · subst q
    have ha : MulAut.conjNormal (1 : Q).out h = a₀ * h * (a₀)⁻¹ := Subtype.ext rfl
    rw [ha, ← mul_apply_eq_comp, ← map_mul, inv_mul_cancel_right, map_mul, mul_apply_eq_comp]
  · exact map_zero _

omit [CompleteSpace E] in
theorem finiteIndexInducedIdentityProjection_apply (x : P) (q : Q) :
    A x q = if q = 1 then x q else 0 := by
  rw [ContinuousLinearMap.comp_apply, finiteIndexInducedIdentityInclusion_apply]
  split_ifs with he
  · subst q
    change π a₀ (π (a₀)⁻¹ (x (1 : Q))) = _
    rw [← mul_apply_eq_comp, ← map_mul, mul_inv_cancel, map_one, one_apply_eq_self]
  · rfl

omit [CompleteSpace E] in
theorem finiteIndexInducedIdentityProjection_commute : ∀ g ∈ H, Commute A (σ g) := by
  intro g hg
  change A * σ g = σ g * A
  ext x q
  rw [mul_apply_eq_comp, mul_apply_eq_comp, finiteIndexInducedIdentityProjection_apply,
    finiteIndexInducedAction_apply_subgroup H π ⟨g,hg⟩,
    finiteIndexInducedAction_apply_subgroup H π ⟨g,hg⟩,
    finiteIndexInducedIdentityProjection_apply]
  split_ifs <;> simp

local notation "hA" => finiteIndexInducedIdentityProjection_commute H π

omit [CompleteSpace E] in
theorem finiteIndexInduced_quotientConjugate_apply (j : Q) (x : P) (q : Q) :
    quotientConjugate σ H A hA j x q = if q * j = 1 then x q else 0 := by
  rw [quotientConjugate_out, mul_apply_eq_comp, mul_apply_eq_comp,
    finiteIndexInducedAction_apply, finiteIndexInducedIdentityProjection_apply]
  have hj : QuotientGroup.mk' H j.out = j := QuotientGroup.out_eq' _
  split_ifs with he he'
  · change σ j.out (σ j.out⁻¹ x) q = x q
    rw [← mul_apply_eq_comp, ← map_mul, mul_inv_cancel, map_one, one_apply_eq_self]
  · exact False.elim (he' (hj ▸ he))
  · exact False.elim (he (by rwa [hj]))
  · exact map_zero _

omit [CompleteSpace E] in
theorem finiteIndexInduced_sum_identityProjection :
    finiteIndexConjugateSum σ H A hA = ContinuousLinearMap.id ℂ P := by
  rw [finiteIndexConjugateSum, finsum_eq_sum_of_fintype]
  ext x q
  simp only [sum_apply, ContinuousLinearMap.id_apply]
  change (PiLp.proj (𝕜 := ℂ) 2 (fun _ : Q => E) q) (∑ j, quotientConjugate σ H A hA j x) = x q
  rw [map_sum]
  simp only [PiLp.proj_apply, finiteIndexInduced_quotientConjugate_apply,
    mul_eq_one_iff_inv_eq, Finset.sum_ite_eq, Finset.mem_univ, ite_true]

theorem conjugateCompressionTraceSum_finiteIndexInducedAction
    (r : Q → G) (hr : ∀ q, QuotientGroup.mk (r q) = q)
    (T : P →L[ℂ] P) (hT : IsTraceClass T) :
    conjugateCompressionTraceSum σ i p H r T = operatorTrace T := by
  simpa only [one_mul] using conjugateCompressionTraceSum_eq_mul σ i p H hA (c := 1)
    (by rw [one_smul, finiteIndexInduced_sum_identityProjection]) r hr T hT

end Langlands.RealReductive
