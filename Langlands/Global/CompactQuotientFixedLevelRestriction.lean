import Langlands.Global.CompactQuotientSubgroupAverage

/-! # Restriction to a compact quotient at fixed level -/

noncomputable section

open MeasureTheory Set Topology

namespace Langlands.Global.LeftCosetSpace

universe u v

variable {H : Type u} {N : Type v} [Group H] [Group N]
  [TopologicalSpace H] [TopologicalSpace N] [IsTopologicalGroup H] [IsTopologicalGroup N]
  (Γ : Subgroup H) (Δ : Subgroup N) (j : N →* H) (hj : Δ ≤ Γ.comap j)

/-- The map from the inner quotient to the outer quotient induced by the group homomorphism. -/
def subgroupQuotientMap : LeftCosetSpace Δ → LeftCosetSpace Γ :=
  lift Δ (mk Γ ∘ j) (fun d n => by
    change mk Γ (j ((d : N) * n)) = mk Γ (j n)
    rw [map_mul]
    exact mk_subgroup_mul Γ ⟨j d, hj d.property⟩ (j n))

@[simp] theorem subgroupQuotientMap_mk (n : N) :
    subgroupQuotientMap Γ Δ j hj (mk Δ n) = mk Γ (j n) := rfl

theorem continuous_subgroupQuotientMap (hjc : Continuous j) :
    Continuous (subgroupQuotientMap Γ Δ j hj) :=
  (continuous_iff Δ).mpr ((continuous_mk Γ).comp hjc)

theorem subgroupQuotientMap_rightTranslate (n : N) (q : LeftCosetSpace Δ) :
    subgroupQuotientMap Γ Δ j hj (rightTranslate Δ n q) =
      rightTranslate Γ (j n) (subgroupQuotientMap Γ Δ j hj q) := by
  obtain ⟨x, rfl⟩ := mk_surjective Δ q
  rw [rightTranslate_mk, subgroupQuotientMap_mk, subgroupQuotientMap_mk,
    rightTranslate_mk, map_mul]

variable [MeasurableSpace (LeftCosetSpace Δ)] [BorelSpace (LeftCosetSpace Δ)]
  (μ : Measure (LeftCosetSpace Δ)) [IsProbabilityMeasure μ]
  (hconj : ∀ γ : Γ, ∃ e : LeftCosetSpace Δ ≃ₜ LeftCosetSpace Δ,
    MeasurePreserving e μ μ ∧ ∀ n : N,
      mk Γ (j n * γ) = subgroupFiberEval Γ Δ j hj id 1 (e (mk Δ n)))
  (hμ : ∀ n : N, MeasurePreserving (rightTranslate Δ n) μ μ)
  [CompactSpace (LeftCosetSpace Δ)] [CompactSpace (LeftCosetSpace Γ)]

variable [T2Space H] [LocallyCompactSpace H] [MeasurableSpace H] [BorelSpace H]
  (hΓ : IsClosed (Γ : Set H)) [MeasurableSpace Γ] [BorelSpace Γ]
  (η : Measure Γ) [η.IsHaarMeasure] [η.Regular] [η.IsMulRightInvariant]
  [MeasurableSpace (LeftCosetSpace Γ)] [BorelSpace (LeftCosetSpace Γ)]
  (ν : Measure (LeftCosetSpace Γ)) [ν.Regular] [IsProbabilityMeasure ν] [ν.IsOpenPosMeasure]
  (hν : ∀ h : H, MeasurePreserving (rightTranslate Γ h) ν ν)

variable (S K : Subgroup H) (O : OpenSubgroup H)
  (hO : ∀ x ∈ O, ∃ (γ : Γ) (n : N) (s : S) (k : K), x = (γ : H) * (j n * s * k))

/-- The open part of the outer quotient occupied by the fixed-level restriction. -/
def fixedLevelRestrictionMass : ℝ :=
  ν.real (mk Γ '' (O : Set H))

theorem fixedLevelRestrictionMass_pos :
    0 < fixedLevelRestrictionMass Γ ν O := by
  have ho : IsOpen (mk Γ '' (O : Set H)) :=
    (isOpenQuotientMap_mk Γ).isOpenMap _ O.isOpen
  exact ENNReal.toReal_pos (ho.measure_pos ν ⟨mk Γ 1, ⟨1, O.one_mem, rfl⟩⟩).ne'
    (measure_ne_top ν _)

include hμ hO in
private theorem compactAverage_sqNorm_eq_on_open (f : LeftCosetSpace Γ → ℂ)
    (hχ : ∀ (s : S) (q : LeftCosetSpace Γ), ‖f (rightTranslate Γ s q)‖ = ‖f q‖)
    (hK : ∀ (k : K) (q : LeftCosetSpace Γ), f (rightTranslate Γ k q) = f q)
    {q : LeftCosetSpace Γ} (hq : q ∈ mk Γ '' (O : Set H)) :
    compactSubgroupAverage Γ Δ j hj μ hconj (fun q' => ‖f q'‖ ^ 2) q =
      ∫ r, ‖f (subgroupQuotientMap Γ Δ j hj r)‖ ^ 2 ∂μ := by
  obtain ⟨x, hx, rfl⟩ := hq
  obtain ⟨γ, n, s, k, rfl⟩ := hO x hx
  rw [mk_subgroup_mul, compactSubgroupAverage_mk]
  have heq : subgroupFiberEval Γ Δ j hj (fun q' => ‖f q'‖ ^ 2) (j n * s * k) =
      (fun r => ‖f (subgroupQuotientMap Γ Δ j hj r)‖ ^ 2) ∘ rightTranslate Δ n := by
    funext r
    obtain ⟨a, rfl⟩ := mk_surjective Δ r
    rw [Function.comp_apply, subgroupFiberEval_mk, rightTranslate_mk, subgroupQuotientMap_mk]
    rw [← mul_assoc, ← rightTranslate_mk, hK]
    rw [← mul_assoc, ← rightTranslate_mk, hχ, map_mul]
  rw [heq]
  exact (hμ n).integral_comp (rightTranslateHomeomorph Δ n).measurableEmbedding
    (fun r : LeftCosetSpace Δ => ‖f (subgroupQuotientMap Γ Δ j hj r)‖ ^ 2)

include hΓ η hν hconj hμ hO in
/-- On right `K`-invariant functions with norm invariance under the factor `S`, the
square integral over the inner quotient is bounded by the outer square integral divided by the
mass of the open product image. -/
theorem integral_sqNorm_subgroupQuotientMap_le (hjc : Continuous j)
    (f : C(LeftCosetSpace Γ, ℂ))
    (hχ : ∀ (s : S) (q : LeftCosetSpace Γ), ‖f (rightTranslate Γ s q)‖ = ‖f q‖)
    (hK : ∀ (k : K) (q : LeftCosetSpace Γ), f (rightTranslate Γ k q) = f q) :
    fixedLevelRestrictionMass Γ ν O *
        (∫ r, ‖f (subgroupQuotientMap Γ Δ j hj r)‖ ^ 2 ∂μ) ≤
      ∫ q, ‖f q‖ ^ 2 ∂ν := by
  let B := mk Γ '' (O : Set H)
  let c := ∫ r, ‖f (subgroupQuotientMap Γ Δ j hj r)‖ ^ 2 ∂μ
  let F : LeftCosetSpace Γ → ℝ := fun q => ‖f q‖ ^ 2
  let A := compactSubgroupAverage Γ Δ j hj μ hconj F
  have hB : MeasurableSet B := ((isOpenQuotientMap_mk Γ).isOpenMap _ O.isOpen).measurableSet
  have hF : Continuous F := f.continuous.norm.pow 2
  have hA : Continuous A := continuous_compactSubgroupAverage Γ Δ j hj hjc μ hconj hF
  have hAi : Integrable A ν := hA.integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)
  have hpos (q : LeftCosetSpace Γ) : 0 ≤ A q := by
    obtain ⟨x, rfl⟩ := mk_surjective Γ q
    change 0 ≤ compactSubgroupAverage Γ Δ j hj μ hconj F (mk Γ x)
    rw [compactSubgroupAverage_mk]
    exact integral_nonneg (fun r => by
      obtain ⟨n, rfl⟩ := mk_surjective Δ r
      rw [subgroupFiberEval_mk]
      exact sq_nonneg _)
  have hl (q : LeftCosetSpace Γ) : B.indicator (fun _ => c) q ≤ A q := by
    by_cases hq : q ∈ B
    · rw [indicator_of_mem hq]
      exact le_of_eq (compactAverage_sqNorm_eq_on_open Γ Δ j hj μ hconj hμ S K O hO
        f hχ hK hq).symm
    · rw [indicator_of_notMem hq]
      exact hpos q
  have hle := integral_mono_ae ((integrable_const c).indicator hB) hAi
    (Filter.Eventually.of_forall hl)
  rw [integral_indicator hB, setIntegral_const, smul_eq_mul] at hle
  change ν.real B * c ≤ ∫ q, A q ∂ν at hle
  rw [integral_compactSubgroupAverage_real Γ Δ j hj hjc μ hconj hΓ η ν hν hF] at hle
  exact hle

end Langlands.Global.LeftCosetSpace
