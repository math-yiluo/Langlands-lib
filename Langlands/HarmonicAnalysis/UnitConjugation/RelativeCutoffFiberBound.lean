import Langlands.HarmonicAnalysis.UnitConjugation.CartanRelativeCutoffVolume

/-! # Norm cutoffs in relative central quotient fibers -/

noncomputable section

namespace Langlands.QuotientIntegration

open MeasureTheory Set

universe u

variable {A : Type u} [NormedRing A]

@[simp]
theorem normalLeftQuotientHomeomorph_relativeLeftQuotientMap_mk
    (H : Subgroup Aˣ) (g : Aˣ) (h : H) :
    normalLeftQuotientHomeomorph (Subgroup.center Aˣ)
      (relativeLeftQuotientMap (Subgroup.center Aˣ) H g
        (leftQuotientMap ((Subgroup.center Aˣ).subgroupOf H) h)) =
      ((h.val * g : Aˣ) : Aˣ ⧸ Subgroup.center Aˣ) := by
  rw [relativeLeftQuotientMap_mk]
  rfl

/-- A fiber of a central quotient cutoff translates into the relative
cutoff with the square of the ambient radius. -/
def RelativeCutoffFiberBoundStatement (A : Type u) [NormedRing A] : Prop :=
  ∀ (H : Subgroup Aˣ),
    let Z := Subgroup.center Aˣ
    let R := Z.subgroupOf H
    ∀ [MeasurableSpace (LeftQuotient R)] [BorelSpace (LeftQuotient R)]
      (ν : Measure (LeftQuotient R)), (∀ h : H, MeasurePreserving (rightTranslate R h) ν ν) →
    ∀ (r : ℝ), 1 ≤ r →
    ∀ (S : Set (Aˣ ⧸ Z)), S ⊆ QuotientGroup.mk '' unitNormCutoff r →
    ∀ g : Aˣ,
      ν ((normalLeftQuotientHomeomorph Z ∘ relativeLeftQuotientMap Z H g) ⁻¹' S) ≤
        ν (relativeCentralQuotientMap H ⁻¹' (QuotientGroup.mk '' unitNormCutoff (r ^ 2)))

theorem relativeCutoffFiberBound : RelativeCutoffFiberBoundStatement A := by
  classical
  intro H Z R _ _ ν hInv r hr S hS g
  let Q := Aˣ ⧸ Z
  let V := (normalLeftQuotientHomeomorph Z ∘ relativeLeftQuotientMap Z H g) ⁻¹' S
  let W := relativeCentralQuotientMap H ⁻¹' (QuotientGroup.mk '' unitNormCutoff (r ^ 2) : Set Q)
  change ν V ≤ ν W
  by_cases hne : V.Nonempty
  · obtain ⟨q₀, hq₀⟩ := hne
    obtain ⟨h₀, rfl⟩ := Quotient.exists_rep q₀
    have h₀S : ((h₀.val * g : Aˣ) : Q) ∈ S := hq₀
    obtain ⟨u₀, hu₀, hu₀q⟩ := hS h₀S
    let T := rightTranslate R h₀⁻¹
    have hSub : V ⊆ T ⁻¹' W := by
      intro q hq
      induction q using Quotient.inductionOn with
      | h h =>
        have hqS : ((h.val * g : Aˣ) : Q) ∈ S := hq
        obtain ⟨u, hu, huq⟩ := hS hqS
        change relativeCentralQuotientMap H (leftQuotientMap R (h * h₀⁻¹)) ∈
          (QuotientGroup.mk '' unitNormCutoff (r ^ 2) : Set Q)
        rw [relativeCentralQuotientMap_mk]
        have hSize : Langlands.Archimedean.unitHeight (u * u₀⁻¹) ≤ r ^ 2 := by
          refine (Langlands.Archimedean.unitHeight_mul_le _ _).trans ?_
          rw [Langlands.Archimedean.unitHeight_inv, pow_two]
          exact mul_le_mul ((unitSize_le_iff u).2 ⟨hr, hu⟩)
            ((unitSize_le_iff u₀).2 ⟨hr, hu₀⟩)
            (zero_le_one.trans (Langlands.Archimedean.one_le_unitHeight _)) (zero_le_one.trans hr)
        refine ⟨u * u₀⁻¹, ((unitSize_le_iff _).1 hSize).2, ?_⟩
        change ((u * u₀⁻¹ : Aˣ) : Q) = ((h.val * h₀.val⁻¹ : Aˣ) : Q)
        calc
          _ = (((h.val * g) * (h₀.val * g)⁻¹ : Aˣ) : Q) := by
            rw [QuotientGroup.mk_mul, QuotientGroup.mk_mul, QuotientGroup.mk_inv,
              QuotientGroup.mk_inv, huq, hu₀q]
          _ = _ := by rw [mul_inv_rev, ← mul_assoc, mul_inv_cancel_right]
    calc
      ν V ≤ ν (T ⁻¹' W) := measure_mono hSub
      _ = ν.map T W := (T.toMeasurableEquiv.measurableEmbedding.map_apply ν W).symm
      _ = ν W := congrArg (fun μ : Measure (LeftQuotient R) => μ W) (hInv h₀⁻¹).map_eq
  · rw [not_nonempty_iff_eq_empty.mp hne, measure_empty]
    exact bot_le

end Langlands.QuotientIntegration
