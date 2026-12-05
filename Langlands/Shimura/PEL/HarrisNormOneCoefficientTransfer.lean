import Langlands.Shimura.PEL.HarrisKottwitzHaarScaling
import Langlands.Shimura.PEL.HarrisKottwitzRepresentationEquivalence

/-! # Matrix coefficients on the two multiplier components -/

noncomputable section

open Algebra NumberField MeasureTheory MeasureTheory.Measure Langlands.Archimedean
open scoped ENNReal InnerProductSpace

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 800000

namespace Langlands.Shimura.KottwitzReal

universe u v w h

section Multiplier

variable {A : Type w} [Ring A] [Algebra ℚ A] (σ : AlgebraInvolution ℚ A)

/-- The multiplier restricted to the absolute multiplier-one real group. -/
abbrev normOneMultiplier : normOne σ →* ℝˣ := (multiplier σ).comp (normOne σ).subtype

/-- The multiplier-one subgroup of the absolute multiplier-one real group. -/
def normOneUnitary : Subgroup (normOne σ) := (normOneMultiplier σ).ker

/-- The real multiplier on the norm-one group takes only the values `1` and `-1`. -/
theorem normOneMultiplier_eq_one_or_neg_one (g : normOne σ) :
    (normOneMultiplier σ g : ℝ) = 1 ∨ (normOneMultiplier σ g : ℝ) = -1 := by
  have hg : (normOneMultiplier σ g) ^ 2 = 1 := g.property
  apply sq_eq_one_iff.mp
  simpa only [Units.val_pow_eq_pow_val, Units.val_one] using
    congrArg (fun r : ℝˣ => (r : ℝ)) hg

/-- The multiplier-one subgroup is open in the norm-one group. -/
theorem isOpen_normOneUnitary : IsOpen (normOneUnitary σ : Set (normOne σ)) := by
  have hs : (normOneUnitary σ : Set (normOne σ)) =
      {g | 0 < (normOneMultiplier σ g : ℝ)} := by
    ext g
    change normOneMultiplier σ g = 1 ↔ 0 < (normOneMultiplier σ g : ℝ)
    rw [← Units.val_eq_one]
    rcases normOneMultiplier_eq_one_or_neg_one σ g with hg | hg <;> rw [hg] <;> norm_num
  rw [hs]
  exact isOpen_lt continuous_const (Units.continuous_val.comp
    ((AlgebraInvolution.Points.continuous_multiplier σ ℝ).comp continuous_subtype_val))

/-- There are at most two cosets, corresponding to the possible multipliers. -/
theorem index_normOneUnitary_le_two : (normOneUnitary σ).index ≤ 2 := by
  change (normOneMultiplier σ).ker.index ≤ 2
  rw [Subgroup.index_ker]
  let S : Set ℝ := {1, -1}
  let : Finite S := ((Set.finite_singleton (-1 : ℝ)).insert 1).to_subtype
  let f : (normOneMultiplier σ).range → S := fun r => ⟨(r.1 : ℝ), by
    obtain ⟨g, hg⟩ := r.2
    rw [← hg]
    exact normOneMultiplier_eq_one_or_neg_one σ g⟩
  calc
    _ ≤ Nat.card S := Nat.card_le_card_of_injective f fun _ _ hab =>
      Subtype.ext (Units.ext (congrArg Subtype.val hab))
    _ = 2 := by rw [Nat.card_coe_set_eq, Set.ncard_pair (by norm_num : (1 : ℝ) ≠ -1)]

/-- Pulling Haar measure back along the inclusion supplies Haar measure on the open subgroup. -/
theorem isHaarMeasure_comap_normOneUnitary [Module.Finite ℚ A]
    (μ : Measure (normOne σ)) [μ.IsHaarMeasure] :
    (μ.comap (normOneUnitary σ).subtype).IsHaarMeasure := by
  let : SecondCountableTopology (normOne σ) := secondCountableTopology_normOne σ
  exact Measure.IsHaarMeasure.comap (mH := inferInstance) μ (f := (normOneUnitary σ).subtype)
    (isOpen_normOneUnitary σ).isOpenEmbedding_subtypeVal

/-- The subgroup coefficient measured with the pulled-back measure has the same `Lᵖ`
condition as the original function measured on the multiplier-one component. -/
theorem memLp_comap_normOneUnitary_iff (μ : Measure (normOne σ)) {p : ℝ≥0∞}
    {f : normOne σ → ℂ} :
    MemLp (fun g : normOneUnitary σ => f g) p (μ.comap (normOneUnitary σ).subtype) ↔
      MemLp f p (μ.restrict (normOneUnitary σ)) := by
  have he : MeasurableEmbedding ((↑) : normOneUnitary σ → normOne σ) :=
    (isOpen_normOneUnitary σ).isOpenEmbedding_subtypeVal.measurableEmbedding
  have hmap := he.map_comap μ
  rw [Subtype.range_coe] at hmap
  rw [← hmap]
  exact (he.memLp_map_measure_iff (g := f)).symm

end Multiplier

variable {E : Type u} {F : Type v} {A : Type w}
  [Field E] [NumberField E] [NumberField.IsTotallyReal E]
  [Field F] [NumberField F] [NumberField.IsTotallyComplex F]
  [Algebra E F] [IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A]
  {n : ℕ} {D : CentralSimpleUnitaryData E F A n}
  {Φ : (E →+* ℝ) → (F →+* ℂ)} {C : HarrisSignatureCharts D.toSecondKindInvolution n Φ}

local notation "σ" => D.rationalInvolution
local notation "G" => AlgebraInvolution.Points σ ℝ
local notation "G₁" => ↥(normOne σ)
local notation "U" => normOneUnitary σ

namespace RealRepresentation

variable (P : RealRepresentation.{u,v,w,h} D C)

/-- The action restricted to the absolute multiplier-one group. -/
abbrev normOneAction : G₁ →* (P.Space →L[ℂ] P.Space) := P.action.comp (normOne σ).subtype

/-- For a unitary action, `Lᵖ` coefficients for all Hilbert vectors on the multiplier-one
subgroup give `Lᵖ` coefficients on the norm-one group for the original Haar measure. -/
theorem memLp_normOneAction_of_memLp_normOneUnitary (hP : P.IsUnitaryOnNormOne)
    (μ : Measure G₁) [μ.IsHaarMeasure] (p : ℝ≥0∞)
    (h : ∀ x y : P.Space,
      MemLp (fun g : U => ⟪x, P.normOneAction g y⟫_ℂ) p (μ.comap (U).subtype))
    (x y : P.Space) : MemLp (fun g : G₁ => ⟪x, P.normOneAction g y⟫_ℂ) p μ := by
  let : Module.Finite ℚ A := D.finite_rat
  let : SecondCountableTopology G₁ := secondCountableTopology_normOne σ
  let f : G₁ → ℂ := fun g => ⟪x, P.normOneAction g y⟫_ℂ
  have h₁ : MemLp f p (μ.restrict U) := (memLp_comap_normOneUnitary_iff σ μ).mp (h x y)
  by_cases ht : ∃ t : G₁, (normOneMultiplier σ t : ℝ) = -1
  · obtain ⟨t, ht⟩ := ht
    have hpre : (fun g : G₁ => t * g) ⁻¹' (U : Set G₁)ᶜ = U := by
      ext g
      change (¬ normOneMultiplier σ (t * g) = 1) ↔ normOneMultiplier σ g = 1
      simp only [← Units.val_eq_one, map_mul, Units.val_mul, ht]
      rcases normOneMultiplier_eq_one_or_neg_one σ g with hg | hg <;> rw [hg] <;> norm_num
    have hμ : (μ.restrict U).map (fun g => t * g) = μ.restrict (U : Set G₁)ᶜ := by
      have hm := measurePreserving_mul_left μ t
      calc
        _ = (μ.restrict ((fun g => t * g) ⁻¹' (U : Set G₁)ᶜ)).map (fun g => t * g) := by rw [hpre]
        _ = (μ.map (fun g => t * g)).restrict (U : Set G₁)ᶜ :=
          (Measure.restrict_map hm.measurable (isOpen_normOneUnitary σ).measurableSet.compl).symm
        _ = _ := by rw [hm.map_eq]
    have hcomp : f ∘ (fun g => t * g) = fun g => ⟪P.normOneAction t⁻¹ x, P.normOneAction g y⟫_ℂ := by
      funext g
      have hinv : P.normOneAction t (P.normOneAction t⁻¹ x) = x := by
        rw [← mul_apply_eq_comp, ← map_mul, mul_inv_cancel, map_one, one_apply_eq_self]
      calc
        f (t * g) = ⟪P.normOneAction t (P.normOneAction t⁻¹ x),
            P.normOneAction t (P.normOneAction g y)⟫_ℂ := by
          change ⟪x, P.normOneAction (t * g) y⟫_ℂ = _
          rw [hinv, map_mul, mul_apply_eq_comp]
        _ = _ := hP t _ _
    have h₂ : MemLp f p (μ.restrict (U : Set G₁)ᶜ) := by
      rw [← hμ]
      apply ((measurableEmbedding_mulLeft t).memLp_map_measure_iff (g := f)).mpr
      rw [hcomp]
      exact (memLp_comap_normOneUnitary_iff σ μ).mp (h (P.normOneAction t⁻¹ x) y)
    rw [← μ.restrict_add_restrict_compl (isOpen_normOneUnitary σ).measurableSet]
    exact h₁.add_measure h₂
  · have htop : (U : Set G₁) = Set.univ := by
      apply Set.eq_univ_of_forall
      intro g
      change normOneMultiplier σ g = 1
      exact Units.val_eq_one.mp ((normOneMultiplier_eq_one_or_neg_one σ g).resolve_right
        (fun hg => ht ⟨g, hg⟩))
    simpa only [htop, Measure.restrict_univ] using h₁

end RealRepresentation

end Langlands.Shimura.KottwitzReal
