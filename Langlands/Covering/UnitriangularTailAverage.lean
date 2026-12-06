import Langlands.Covering.UnitriangularTailPattern
import Langlands.Global.EisensteinConstantTerm.QuotientUnfolding

/-! # Averaging in the final columns of the adelic upper unitriangular group -/

noncomputable section

set_option autoImplicit false

namespace Langlands.Covering.GenuineAutomorphic

open MeasureTheory Langlands.GeneralLinear Langlands.Global NumberField Filter Topology

universe u v

variable {K : Type u} [Field K] [NumberField K] {r : ℕ} (t : ℕ)

local notation "P" => tailUpperPattern (r := r) t
local notation "hP" => tailUpperTransitive (r := r) t
local notation "T" => TailUpper (Adeles K) r t
local notation "T₀" => TailUpper K r t
local notation "Δ" => rationalPatternSubgroup K P hP
local notation "D" => patternAdeleDomain K P hP

private local instance : MeasurableSpace (Adeles K) := borel _
private local instance : BorelSpace (Adeles K) := ⟨rfl⟩
private local instance : SecondCountableTopology (Adeles K) := adeles_secondCountableTopology K
private local instance : LocallyCompactSpace (Adeles K) := adeles_locallyCompactSpace K
private local instance : MeasurableSpace T := borel _
private local instance : BorelSpace T := ⟨rfl⟩
private local instance : SecondCountableTopology T :=
  (unitriangularPatternHomeomorph (R := Adeles K) P hP).secondCountableTopology

private theorem unique_rational_tail_translate (x : T) : ∃! q : Δ, q.val * x ∈ D := by
  obtain ⟨q, hq, hu⟩ := existsUnique_rationalPattern_mul_mem K P hP x
  refine ⟨⟨_, ⟨q, rfl⟩⟩, hq, ?_⟩
  rintro ⟨_, q', rfl⟩ hq'
  exact Subtype.ext (congrArg (rationalPatternHom K P hP) (hu _ hq'))

variable (μ : Measure (Adeles K))

local notation "ν" => patternAdeleMeasure K P hP μ

private theorem setIntegral_tail_mul_right (hμ : IsCovolumeOneAdeleHaar μ)
    (f : T → ℂ) (hf : ∀ (q : Δ) x, f (q.val * x) = f x) (a : T) :
    ∫ x in D, f (x * a) ∂ν = ∫ x in D, f x ∂ν := by
  have := hμ.1
  have : Countable Δ := countable_rationalPatternSubgroup K P hP
  have : (ν).IsMulLeftInvariant := patternAdeleMeasure_isMulLeftInvariant K P hP μ
  have : (ν).IsMulRightInvariant := patternAdeleMeasure_isMulRightInvariant K P hP μ
  have hD := isFundamentalDomain_patternAdeleDomain K P hP ν
  let e := Equiv.mulRight a
  have he : IsFundamentalDomain Δ (e '' D) ν := by
    rw [e.image_eq_preimage_symm]
    exact hD.preimage_of_equiv (measurePreserving_mul_right ν a⁻¹).quasiMeasurePreserving
      Function.bijective_id (fun q x => by change ((q : T) * x) * a⁻¹ = q.val * (x * a⁻¹); simp [mul_assoc])
  calc
    _ = ∫ x in e '' D, f x ∂ν :=
      ((measurePreserving_mul_right ν a).setIntegral_image_emb (measurableEmbedding_mulRight a) f D).symm
    _ = _ := he.setIntegral_eq hD hf

private theorem tail_conj_rational_comm (a : upperUnipotent r K) (x : T₀) :
    MulAut.conjNormal (rationalUpperUnipotent a) (rationalPatternHom K P hP x) =
      rationalPatternHom K P hP (MulAut.conjNormal a x) := by
  apply Subtype.ext
  change rationalUpperUnipotent a * rationalUpperUnipotent x.val * (rationalUpperUnipotent a)⁻¹ =
    rationalUpperUnipotent (a * x.val * a⁻¹)
  simp [map_mul, map_inv]

private theorem setIntegral_tail_rational_conj (hμ : IsCovolumeOneAdeleHaar μ)
    (f : T → ℂ) (hf : ∀ (q : Δ) x, f (q.val * x) = f x) (a : upperUnipotent r K) :
    (∫ x in D, f (MulAut.conjNormal (rationalUpperUnipotent a) x) ∂ν) = ∫ x in D, f x ∂ν := by
  have := hμ.1
  have : Countable Δ := countable_rationalPatternSubgroup K P hP
  have : (ν).IsMulLeftInvariant := patternAdeleMeasure_isMulLeftInvariant K P hP μ
  let b := rationalUpperUnipotent a
  let e := MulAut.conjNormal (H := TailUpper (Adeles K) r t) b
  let ee : T ≃ₜ T :=
    { toEquiv := e.toEquiv
      continuous_toFun := continuous_unitriangularPattern_conj P hP b
      continuous_invFun := by
        change Continuous (MulAut.conjNormal (H := TailUpper (Adeles K) r t) b⁻¹)
        exact continuous_unitriangularPattern_conj P hP b⁻¹ }
  let c := unitriangularPatternHomeomorph (R := Adeles K) P hP
  let η := Measure.pi (fun _ : UnitriangularPatternEntry P => μ)
  have he : MeasurePreserving ee ν ν := by
    refine ⟨ee.measurable, ?_⟩
    have hp := measurePreserving_unitriangularPattern_conj P hP μ b
    change (η.map c.symm).map ee = η.map c.symm
    rw [Measure.map_map ee.measurable c.symm.measurable]
    have hcomp : ee ∘ c.symm = c.symm ∘ (fun X => c (MulAut.conjNormal b (c.symm X))) := by
      funext X
      exact (c.symm_apply_apply _).symm
    rw [hcomp, ← Measure.map_map c.symm.measurable hp.measurable, hp.map_eq]
  have hl (x : T) : e.symm x ∈ Δ ↔ x ∈ Δ := by
    constructor
    · rintro ⟨q, hq⟩
      refine ⟨MulAut.conjNormal a q, ?_⟩
      rw [← tail_conj_rational_comm, hq]
      exact e.apply_symm_apply x
    · rintro ⟨q, rfl⟩
      refine ⟨MulAut.conjNormal a⁻¹ q, ?_⟩
      rw [← tail_conj_rational_comm, map_inv]
      rfl
  have hD := isFundamentalDomain_patternAdeleDomain K P hP ν
  have hE : IsFundamentalDomain Δ (ee '' D) ν := by
    change IsFundamentalDomain Δ (ee.toEquiv '' D) ν
    rw [ee.toEquiv.image_eq_preimage_symm]
    exact IsFundamentalDomain.mk'
      (ee.symm.measurable (measurableSet_patternAdeleDomain K P hP)).nullMeasurableSet
      (EisensteinConstantTerm.existsUnique_mem_preimage Δ (unique_rational_tail_translate t) e.symm hl)
  exact (((he.setIntegral_image_emb ee.toMeasurableEquiv.measurableEmbedding f D).symm).trans
    (hE.setIntegral_eq hD hf))

section Cover

variable {E : Type v} [Group E] [TopologicalSpace E]
  (l : upperUnipotent r (Adeles K) →* E) (φ : E → ℂ)

/-- The average over the final-column quotient, using the product fundamental domain. -/
def unitriangularTailAverage (g : E) : ℂ := ∫ x in D, φ (l x.val * g) ∂ν

variable (hrat : ∀ (a : upperUnipotent r K) (g : E), φ (l (rationalUpperUnipotent a) * g) = φ g)

include hrat in
omit [TopologicalSpace E] in
private theorem tail_integrand_invariant (g : E) (q : Δ) (x : T) :
    φ (l (q.val * x).val * g) = φ (l x.val * g) := by
  obtain ⟨a, ha⟩ := q.property
  change φ (l (q.val.val * x.val) * g) = _
  rw [← ha, map_mul, mul_assoc]
  exact hrat a.val _

include hrat in
omit [TopologicalSpace E] in
/-- The average is invariant under the lifted adelic tail subgroup. -/
theorem unitriangularTailAverage_tail_mul (hμ : IsCovolumeOneAdeleHaar μ) (a : T) (g : E) :
    unitriangularTailAverage t μ l φ (l a.val * g) = unitriangularTailAverage t μ l φ g := by
  have he (x : T) : φ (l x.val * (l a.val * g)) = φ (l (x * a).val * g) := by
    change _ = φ (l (x.val * a.val) * g)
    rw [map_mul, mul_assoc]
  unfold unitriangularTailAverage
  simp only [he]
  exact setIntegral_tail_mul_right t μ hμ (fun x => φ (l x.val * g))
    (tail_integrand_invariant t l φ hrat g) a

include hrat in
omit [TopologicalSpace E] in
/-- The average preserves invariance under the full lifted rational upper unitriangular group. -/
theorem unitriangularTailAverage_rational_mul (hμ : IsCovolumeOneAdeleHaar μ)
    (a : upperUnipotent r K) (g : E) :
    unitriangularTailAverage t μ l φ (l (rationalUpperUnipotent a) * g) =
      unitriangularTailAverage t μ l φ g := by
  have he (x : T) : φ (l x.val * (l (rationalUpperUnipotent a) * g)) =
      φ (l (MulAut.conjNormal (rationalUpperUnipotent a⁻¹) x).val * g) := by
    rw [← hrat a (l (MulAut.conjNormal (rationalUpperUnipotent a⁻¹) x).val * g),
      MulAut.conjNormal_apply, map_inv, inv_inv, map_mul, map_mul]
    congr 1
    simp only [map_inv]
    group
  unfold unitriangularTailAverage
  simp only [he]
  exact setIntegral_tail_rational_conj t μ hμ (fun x => φ (l x.val * g))
    (tail_integrand_invariant t l φ hrat g) a⁻¹

variable [ContinuousMul E]

/-- A continuous function is integrable on each of the compactly contained tail domains. -/
theorem integrableOn_unitriangularTail (hμ : IsCovolumeOneAdeleHaar μ) (hl : Continuous l)
    (hφ : Continuous φ) (g : E) : IntegrableOn (fun x : T => φ (l x.val * g)) D ν := by
  have hc : Continuous (fun x : T => φ (l x.val * g)) :=
    hφ.comp ((hl.comp continuous_subtype_val).mul continuous_const)
  obtain ⟨C, hC, hDC⟩ := patternAdeleDomain_subset_compact K P hP
  obtain ⟨M, hM⟩ := hC.bddAbove_image hc.norm.continuousOn
  refine Measure.integrableOn_of_bounded ?_ hc.aestronglyMeasurable (M := M) ?_
  · rw [patternAdeleMeasure_domain K P hP μ hμ]
    exact ENNReal.one_ne_top
  · filter_upwards [ae_restrict_mem (measurableSet_patternAdeleDomain K P hP)] with x hx
    exact hM ⟨x, hDC hx, rfl⟩

/-- Final-column averaging takes continuous functions to continuous functions. -/
theorem continuous_unitriangularTailAverage (hμ : IsCovolumeOneAdeleHaar μ) (hl : Continuous l)
    (hφ : Continuous φ) : Continuous (unitriangularTailAverage t μ l φ) := by
  let νD : Measure T := (ν).restrict D
  have : IsProbabilityMeasure νD := ⟨by
    rw [Measure.restrict_apply_univ, patternAdeleMeasure_domain K P hP μ hμ]⟩
  have hI (g : E) : Integrable (fun x : T => φ (l x.val * g)) νD :=
    integrableOn_unitriangularTail t μ l φ hμ hl hφ g
  obtain ⟨C, hC, hDC⟩ := patternAdeleDomain_subset_compact K P hP
  rw [continuous_iff_continuousAt]
  intro g
  apply Metric.continuousAt_iff'.2
  intro ε hε
  have hc : Continuous (fun z : E × T => ‖φ (l z.2.val * z.1) - φ (l z.2.val * g)‖) := by
    have hl' : Continuous (fun z : E × T => l z.2.val) :=
      hl.comp (continuous_subtype_val.comp continuous_snd)
    exact ((hφ.comp (hl'.mul continuous_fst)).sub (hφ.comp (hl'.mul continuous_const))).norm
  have he : ∀ᶠ z in 𝓝 g, ∀ x ∈ C, ‖φ (l x.val * z) - φ (l x.val * g)‖ < ε / 2 := by
    apply hC.eventually_forall_of_forall_eventually
    intro x _
    apply hc.continuousAt.eventually_lt continuousAt_const
    simpa using half_pos hε
  filter_upwards [he] with z hz
  change dist (∫ x, φ (l x.val * z) ∂νD) (∫ x, φ (l x.val * g) ∂νD) < ε
  rw [dist_eq_norm, ← integral_sub (hI z) (hI g)]
  have hbound : ∀ᵐ x ∂νD, ‖φ (l x.val * z) - φ (l x.val * g)‖ ≤ ε / 2 := by
    filter_upwards [ae_restrict_mem (measurableSet_patternAdeleDomain K P hP)] with x hx
    exact (hz x (hDC hx)).le
  have hn := norm_integral_le_of_norm_le_const hbound
  rw [probReal_univ, mul_one] at hn
  exact hn.trans_lt (half_lt_self hε)

end Cover

end Langlands.Covering.GenuineAutomorphic
