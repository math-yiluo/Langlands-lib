import Langlands.Covering.KazhdanPatterson.KPArchQuotientFactor
import Langlands.Covering.KazhdanPatterson.KPArchSplitHaar
import Langlands.BaseChange.GeneralLinearFiniteAlgebra
import Langlands.BaseChange.OrbitalIntegral

/-! # Integrating on the centralizer quotient of a split regular element -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
open scoped Matrix.Norms.Operator ENNReal
namespace Langlands.KazhdanPatterson.KPArchRadial
open Langlands.Archimedean BaseChange TraceFormula QuotientIntegration
open _root_.MeasureTheory _root_.MeasureTheory.Measure
attribute [local instance high] BaseChange.leftQuotientMeasurableSpace
attribute [local instance] BaseChange.leftQuotient_borelSpace

variable {𝕜 : Type*} [RCLike 𝕜]
local notation "G" => (Matrix (Fin 2) (Fin 2) 𝕜)ˣ
local notation "U" => Matrix.unitaryGroup (Fin 2) 𝕜
local notation "K" => unitaryCompact 𝕜 2
variable {a b : 𝕜ˣ}
local notation "T" => glCentralizer (triangle a b 0)

theorem mem_splitCentralizer (hab : a ≠ b) (g : G) :
    g ∈ T ↔ g.val 0 1 = 0 ∧ g.val 1 0 = 0 := by
  rw [glCentralizer_eq_centralizer, Subgroup.mem_centralizer_singleton_iff]
  have h : (a : 𝕜) ≠ b := fun e => hab (Units.ext e)
  constructor
  · intro he
    have he' (i j : Fin 2) := congrArg (fun x : G => x.val i j) he
    have h₁ := he' 0 1
    have h₂ := he' 1 0
    simp [triangle_val, Matrix.mul_apply, Fin.sum_univ_two] at h₁ h₂
    exact ⟨Classical.byContradiction fun hn => h (mul_left_cancel₀ hn (by rw [h₁, mul_comm])),
      Classical.byContradiction fun hn => h (mul_left_cancel₀ hn (by rw [h₂, mul_comm]))⟩
  · rintro ⟨h₁,h₂⟩
    apply Units.ext
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [triangle_val, Matrix.mul_apply, Fin.sum_univ_two, h₁, h₂, mul_comm]

variable {E : Type*} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
  (e : E ≃ₜ* (Matrix (Fin 2) (Fin 2) 𝕜)ˣ) (x : E) (p : (Matrix (Fin 2) (Fin 2) 𝕜)ˣ)
  (hx : p⁻¹ * e x * p = triangle a b 0)
local notation "H" => twistedCentralizer (MonoidHom.id E) x

/-- Transport of centralizer cosets through a change of field model and eigenbasis. -/
def splitCosets (hx : p⁻¹ * e x * p = triangle a b 0) : LeftQuotient H ≃ₜ LeftQuotient T :=
  Homeomorph.Quotient.congr (e.toHomeomorph.trans (Homeomorph.mulLeft p⁻¹)) (by
    intro u v
    rw [QuotientGroup.rightRel_apply, QuotientGroup.rightRel_apply]
    change v * u⁻¹ ∈ H ↔ (p⁻¹ * e v) * (p⁻¹ * e u)⁻¹ ∈ T
    rw [twistedCentralizer_id, glCentralizer_eq_centralizer,
      Subgroup.mem_centralizer_singleton_iff, Subgroup.mem_centralizer_singleton_iff,
      ← e.injective.eq_iff, ← hx]
    simp only [map_mul, map_inv, mul_inv_rev, inv_inv, mul_assoc, mul_inv_cancel_left,
      mul_right_inj]
    simp only [← mul_assoc, mul_left_inj])

omit [IsTopologicalGroup E] in
theorem splitCosets_mk (y : E) : splitCosets e x p hx (leftQuotientMap H y) =
    leftQuotientMap T (p⁻¹ * e y) := rfl

omit [IsTopologicalGroup E] in
theorem splitCosets_symm_mk (y : G) : (splitCosets e x p hx).symm (leftQuotientMap T y) =
    leftQuotientMap H (e.symm (p * y)) := by
  apply (splitCosets e x p hx).injective
  rw [Homeomorph.apply_symm_apply, splitCosets_mk, e.apply_symm_apply, inv_mul_cancel_left]

private theorem invariant_splitCosets (ν : Measure (LeftQuotient H))
    (hi : ∀ y, MeasurePreserving (rightTranslate H y) ν ν) (g : G) :
    MeasurePreserving (rightTranslate T g) (ν.map (splitCosets e x p hx))
      (ν.map (splitCosets e x p hx)) := by
  let j := splitCosets e x p hx
  have he : rightTranslate T g ∘ j = j ∘ rightTranslate H (e.symm g) := by
    funext q
    induction q using Quotient.inductionOn with
    | h y =>
      change leftQuotientMap T (p⁻¹ * e y * g) = leftQuotientMap T (p⁻¹ * e (y * e.symm g))
      rw [map_mul, e.apply_symm_apply, mul_assoc]
  refine ⟨(rightTranslate T g).measurable, ?_⟩
  rw [Measure.map_map (rightTranslate T g).measurable j.measurable, he,
    ← Measure.map_map j.measurable (hi _).measurable, (hi _).map_eq]

private theorem split_comm (hab : a ≠ b) (t s : T) : t * s = s * t := by
  obtain ⟨h₁,h₂⟩ := (mem_splitCentralizer hab _).mp t.property
  obtain ⟨h₃,h₄⟩ := (mem_splitCentralizer hab _).mp s.property
  apply Subtype.ext
  apply Units.ext
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, h₁, h₂, h₃, h₄, mul_comm]

variable [MeasurableSpace 𝕜] [BorelSpace 𝕜]

include hx in
/-- The same constant works for every continuous quotient function whose pullback to
shear and compact coordinates depends only on the shear. -/
theorem integral_splitQuotient (hab : a ≠ b) (ν : Measure (LeftQuotient H)) [ν.Regular]
    (hi : ∀ y, MeasurePreserving (rightTranslate H y) ν ν) (η : Measure 𝕜) [η.IsAddHaarMeasure] :
    ∃ c : ℝ, ∀ (f : LeftQuotient H → ℂ) (_hf : Continuous f) (φ : 𝕜 → ℂ),
      (∀ (z : 𝕜) (k : U), f (leftQuotientMap H (e.symm (p * (shear z * Unitary.toUnits k)))) = φ z) →
      (∫ q, f q ∂ν) = c • (∫ z, φ z ∂η) := by
  let : MeasurableSpace G := borel G
  have : BorelSpace G := ⟨rfl⟩
  have : LocallyCompactSpace G := Units.isOpenEmbedding_val.locallyCompactSpace
  have : SecondCountableTopology G := Units.isOpenEmbedding_val.isEmbedding.secondCountableTopology
  have hT : IsClosed (T : Set G) := by
    change IsClosed {g : G | g⁻¹ * triangle a b 0 * g = triangle a b 0}
    exact isClosed_eq (by fun_prop) continuous_const
  have : LocallyCompactSpace T := hT.locallyCompactSpace
  have : SecondCountableTopology T := inferInstanceAs (SecondCountableTopology (T : Set G))
  have : BorelSpace T := inferInstanceAs (BorelSpace (T : Set G))
  have : CompactSpace K := by
    have h : (K : Set G) = Set.range (Unitary.toUnits : U → G) := by
      ext g
      exact ⟨fun hg => ⟨⟨g.val,hg⟩, Units.ext rfl⟩, by rintro ⟨k,rfl⟩; exact k.property⟩
    apply isCompact_iff_compactSpace.mp
    rw [h]
    exact isCompact_range (Units.isOpenEmbedding_val.isEmbedding.continuous_iff.2
      continuous_subtype_val)
  have : SecondCountableTopology K := inferInstanceAs (SecondCountableTopology (K : Set G))
  have : BorelSpace K := inferInstanceAs (BorelSpace (K : Set G))
  let μ : Measure G := Measure.haar
  let τ : Measure T := Measure.haar
  let κ : Measure K := Measure.haar
  have : μ.IsMulRightInvariant := generalLinear_haar_rightInvariant 𝕜 2 μ
  have : τ.IsMulRightInvariant := by
    refine ⟨fun t => ?_⟩
    rw [show (· * t) = (t * ·) from funext (fun s => split_comm hab s t), map_mul_left_eq_self]
  let j := splitCosets e x p hx
  have : (ν.map j).Regular := Measure.Regular.map j
  obtain ⟨d, -, hd⟩ := splitHaar μ τ η κ (mem_splitCentralizer hab)
  let s := fun y : 𝕜 × K => shear y.1 * y.2.val
  have hs : Continuous s := (continuous_shear.comp continuous_fst).mul
    (continuous_subtype_val.comp continuous_snd)
  obtain ⟨r,hr⟩ := quotientFactors_invariant hT μ τ s hs.measurable (η.prod κ) d hd
    (ν.map j) (invariant_splitCosets e x p hx ν hi)
  refine ⟨r.toReal * κ.real Set.univ, fun f hf φ hφ => ?_⟩
  have hf' : Continuous (fun q => f (j.symm q)) := hf.comp j.symm.continuous
  have hm : Measurable (fun y => leftQuotientMap T (s y)) :=
    (continuous_quotient_mk'.comp hs).measurable
  have he : (∫ q, f q ∂ν) = ∫ q, f (j.symm q) ∂(ν.map j) := by
    rw [integral_map j.measurable.aemeasurable hf'.aestronglyMeasurable]
    simp only [Homeomorph.symm_apply_apply]
  rw [he, hr, integral_smul_measure, quotientFactors,
    integral_map hm.aemeasurable hf'.aestronglyMeasurable, mul_smul, ← integral_fun_fst]
  congr 1
  apply integral_congr_ae
  filter_upwards with y
  change f ((splitCosets e x p hx).symm (leftQuotientMap T (s y))) = φ y.1
  rw [splitCosets_symm_mk]
  have hk : y.2.val = Unitary.toUnits (⟨y.2.val.val,y.2.property⟩ : U) := Units.ext rfl
  unfold s
  rw [hk, hφ]

end Langlands.KazhdanPatterson.KPArchRadial
