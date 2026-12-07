import Langlands.Covering.KazhdanPatterson.KPAdelicTorusInduction
import Langlands.Covering.GenuineBorelIntertwiningTorusLaw

/-!
# Basic properties of the Kazhdan–Patterson section average

For a subgroup `H` of the preimage of the Borel subgroup in a group `E` over `GL_r(𝔸_K)`, a
subgroup `S`, a character `χ` of `H` and a measure `μ` on `H / (S ∩ H)`, the average
`kpSectionAverage p H S hB χ μ f g = ∫ (χ(h) δ_B^{1/2}(h))⁻¹ f(h g) dμ` satisfies:

* it commutes with right translations (`kpSectionAverage_comp_mul_right`);
* when `H` is commutative and `f(s e) = χ(s) δ_B^{1/2}(s) f(e)` for `s ∈ S ∩ H`, its integrand at
  the coset of `h` is `(χ(h) δ_B^{1/2}(h))⁻¹ f(h g)` for every representative `h`
  (`kpSectionAverageIntegrand_mk`), and the average transforms on the left under `H` by
  `χ δ_B^{1/2}` when `μ` is invariant (`kpSectionAverage_mul_left`);
* it is left invariant under an element `u` when every element of `H` conjugates `u` into a set
  under whose elements `f` is left invariant (`kpSectionAverage_conj_mul`), which applies to the
  lifts of the unipotent radicals;
* under the hypotheses of `kpSectionAverageIntegrand_mk` in a topological group, its integrand
  is continuous on the quotient when `f` is continuous on `E` and `χ` and `δ_B^{1/2}` are
  continuous on `H`. It is then integrable for a finite Borel measure on a compact quotient
  (`continuous_kpSectionAverageIntegrand`, `integrable_kpSectionAverageIntegrand`).
-/

noncomputable section

set_option autoImplicit false

namespace Langlands.KazhdanPatterson

open MeasureTheory Langlands.Global Langlands.Covering.GenuineAutomorphic NumberField

universe u v

section Averages

variable {K : Type u} [Field K] [NumberField K] {r : ℕ} {E : Type v} [Group E]
  (p : E →* AdelicGL K r) (H S : Subgroup E) (hB : H ≤ borelPreimage p) (χ : H →* ℂˣ)

/-- The section average commutes with right translations. -/
theorem kpSectionAverage_comp_mul_right [MeasurableSpace (H ⧸ S.subgroupOf H)]
    (μ : Measure (H ⧸ S.subgroupOf H)) (f : E → ℂ) (x g : E) :
    kpSectionAverage p H S hB χ μ (fun y => f (y * x)) g =
      kpSectionAverage p H S hB χ μ f (g * x) := by
  simp only [kpSectionAverage, kpSectionAverageIntegrand, mul_assoc]

/-- The factor `χ(h) δ_B^{1/2}(h)` of the section average. -/
def kpSectionFactor (h : H) : ℂ :=
  (χ h : ℂ) * (borelHalfModulus p ⟨h, hB h.2⟩ : ℂ)

theorem kpSectionFactor_mul (h₁ h₂ : H) :
    kpSectionFactor p H hB χ (h₁ * h₂) =
      kpSectionFactor p H hB χ h₁ * kpSectionFactor p H hB χ h₂ := by
  have hδ : (⟨((h₁ * h₂ : H) : E), hB (h₁ * h₂).2⟩ : borelPreimage p) =
      ⟨h₁, hB h₁.2⟩ * ⟨h₂, hB h₂.2⟩ := rfl
  simp only [kpSectionFactor, map_mul, Units.val_mul, hδ]
  ring

theorem kpSectionFactor_apply (h : H) :
    kpSectionFactor p H hB χ h = (χ h : ℂ) * (borelHalfModulus p ⟨h, hB h.2⟩ : ℂ) :=
  rfl

theorem kpSectionFactor_ne_zero (h : H) : kpSectionFactor p H hB χ h ≠ 0 :=
  mul_ne_zero (Units.ne_zero _) (Units.ne_zero _)

variable {χ} in
theorem continuous_kpSectionFactor [TopologicalSpace E] (hχ : Continuous χ)
    (hδ : Continuous fun h : H => (borelHalfModulus p ⟨h, hB h.2⟩ : ℂ)) :
    Continuous (kpSectionFactor p H hB χ) :=
  (Units.continuous_val.comp hχ).mul hδ

variable {p H S hB χ}

/-- When `H` is commutative and `f(s e) = χ(s) δ_B^{1/2}(s) f(e)` for `s ∈ S ∩ H`, the integrand
of the section average at the coset of `h` is `(χ(h) δ_B^{1/2}(h))⁻¹ f(h g)`: it does not depend
on the representative. -/
theorem kpSectionAverageIntegrand_mk (hH : ∀ a ∈ H, ∀ b ∈ H, a * b = b * a) {f : E → ℂ}
    (hf : ∀ s : H, (s : E) ∈ S → ∀ e, f (s * e) = kpSectionFactor p H hB χ s * f e)
    (h : H) (g : E) :
    kpSectionAverageIntegrand p H S hB χ f g (h : H ⧸ S.subgroupOf H) =
      (kpSectionFactor p H hB χ h)⁻¹ * f (h * g) := by
  set h₀ := kpCosetRepresentative H S (h : H ⧸ S.subgroupOf H) with hh₀
  have hmk : ((h₀ : H) : H ⧸ S.subgroupOf H) = (h : H ⧸ S.subgroupOf H) :=
    Quotient.out_eq (s := QuotientGroup.leftRel (S.subgroupOf H)) _
  have hs : h⁻¹ * h₀ ∈ S.subgroupOf H := QuotientGroup.eq.mp hmk.symm
  set s := h⁻¹ * h₀ with hs_def
  have hsS : ((s : H) : E) ∈ S := hs
  have h₀eq : h₀ = s * h := by
    apply Subtype.ext
    have hc : (h₀ : E) * h = h * h₀ := hH _ h₀.2 _ h.2
    simp only [hs_def, Subgroup.coe_mul, Subgroup.coe_inv]
    rw [mul_assoc, hc, inv_mul_cancel_left]
  change (kpSectionFactor p H hB χ h₀)⁻¹ * f ((h₀ : E) * g) = _
  rw [h₀eq, kpSectionFactor_mul, Subgroup.coe_mul, mul_assoc (s : E), hf s hsS]
  have h₁ := kpSectionFactor_ne_zero p H hB χ s
  have h₂ := kpSectionFactor_ne_zero p H hB χ h
  field_simp

/-- Left translation by `h' ∈ H` of the argument multiplies the integrand by `χ(h') δ_B^{1/2}(h')`
and moves the coset by `h'`. -/
theorem kpSectionAverageIntegrand_mul_left (hH : ∀ a ∈ H, ∀ b ∈ H, a * b = b * a) {f : E → ℂ}
    (hf : ∀ s : H, (s : E) ∈ S → ∀ e, f (s * e) = kpSectionFactor p H hB χ s * f e)
    (h' : H) (g : E) (q : H ⧸ S.subgroupOf H) :
    kpSectionAverageIntegrand p H S hB χ f ((h' : E) * g) q =
      kpSectionFactor p H hB χ h' * kpSectionAverageIntegrand p H S hB χ f g (h' • q) := by
  induction q using QuotientGroup.induction_on with
  | H h =>
    rw [MulAction.Quotient.smul_mk, smul_eq_mul, kpSectionAverageIntegrand_mk hH hf,
      kpSectionAverageIntegrand_mk hH hf, kpSectionFactor_mul, Subgroup.coe_mul]
    have hc : (h : E) * h' = h' * h := hH _ h.2 _ h'.2
    rw [← mul_assoc, hc, mul_assoc]
    have h₁ := kpSectionFactor_ne_zero p H hB χ h'
    have h₂ := kpSectionFactor_ne_zero p H hB χ h
    field_simp

/-- When `μ` is invariant under `H`, the section average transforms on the left under `H` by
`χ δ_B^{1/2}`. -/
theorem kpSectionAverage_mul_left (hH : ∀ a ∈ H, ∀ b ∈ H, a * b = b * a) {f : E → ℂ}
    (hf : ∀ s : H, (s : E) ∈ S → ∀ e, f (s * e) = kpSectionFactor p H hB χ s * f e)
    [MeasurableSpace (H ⧸ S.subgroupOf H)] [MeasurableConstSMul H (H ⧸ S.subgroupOf H)]
    (μ : Measure (H ⧸ S.subgroupOf H)) [SMulInvariantMeasure H (H ⧸ S.subgroupOf H) μ]
    (h' : H) (g : E) :
    kpSectionAverage p H S hB χ μ f ((h' : E) * g) =
      kpSectionFactor p H hB χ h' * kpSectionAverage p H S hB χ μ f g := by
  simp only [kpSectionAverage]
  simp_rw [kpSectionAverageIntegrand_mul_left hH hf h' g]
  rw [integral_const_mul]
  congr 1
  exact integral_smul_eq_self (kpSectionAverageIntegrand p H S hB χ f g)

/-- When every element of `H` conjugates `u` into a set `N` under whose elements `f` is left
invariant, the integrand of the section average is left invariant under `u`. -/
theorem kpSectionAverageIntegrand_conj_mul {f : E → ℂ} {N : Set E}
    (hf : ∀ n ∈ N, ∀ e, f (n * e) = f e) {u : E} (hu : ∀ h : H, (h : E) * u * (h : E)⁻¹ ∈ N)
    (g : E) (q : H ⧸ S.subgroupOf H) :
    kpSectionAverageIntegrand p H S hB χ f (u * g) q =
      kpSectionAverageIntegrand p H S hB χ f g q := by
  simp only [kpSectionAverageIntegrand]
  congr 1
  set h := kpCosetRepresentative H S q
  have hconj : (h : E) * (u * g) = ((h : E) * u * (h : E)⁻¹) * ((h : E) * g) := by group
  rw [hconj, hf _ (hu h)]

/-- The section average is left invariant under `u` when every element of `H` conjugates `u`
into a set under whose elements `f` is left invariant. -/
theorem kpSectionAverage_conj_mul {f : E → ℂ} {N : Set E}
    (hf : ∀ n ∈ N, ∀ e, f (n * e) = f e) {u : E} (hu : ∀ h : H, (h : E) * u * (h : E)⁻¹ ∈ N)
    [MeasurableSpace (H ⧸ S.subgroupOf H)] (μ : Measure (H ⧸ S.subgroupOf H)) (g : E) :
    kpSectionAverage p H S hB χ μ f (u * g) = kpSectionAverage p H S hB χ μ f g := by
  simp only [kpSectionAverage, kpSectionAverageIntegrand_conj_mul hf hu]

section Topology

variable [TopologicalSpace E] [IsTopologicalGroup E]

/-- Under the hypotheses of `kpSectionAverageIntegrand_mk`, the integrand of the section average
is continuous on the quotient `H / (S ∩ H)` when `f` is continuous on `E` and `χ` and
`δ_B^{1/2}` are continuous on `H`. -/
theorem continuous_kpSectionAverageIntegrand (hH : ∀ a ∈ H, ∀ b ∈ H, a * b = b * a)
    {f : E → ℂ} (hf : ∀ s : H, (s : E) ∈ S → ∀ e, f (s * e) = kpSectionFactor p H hB χ s * f e)
    (hfc : Continuous f) (hχ : Continuous χ)
    (hδ : Continuous fun h : H => (borelHalfModulus p ⟨h, hB h.2⟩ : ℂ)) (g : E) :
    Continuous (kpSectionAverageIntegrand p H S hB χ f g) := by
  rw [(QuotientGroup.isQuotientMap_mk (S.subgroupOf H)).continuous_iff]
  have heq : kpSectionAverageIntegrand p H S hB χ f g ∘ QuotientGroup.mk =
      fun h : H => (kpSectionFactor p H hB χ h)⁻¹ * f (h * g) := by
    funext h
    exact kpSectionAverageIntegrand_mk hH hf h g
  rw [heq]
  refine Continuous.mul ?_ (hfc.comp (continuous_subtype_val.mul continuous_const))
  exact (continuous_kpSectionFactor p H hB hχ hδ).inv₀ (kpSectionFactor_ne_zero p H hB χ)

/-- On a compact quotient, the integrand of the section average is integrable for every finite
Borel measure, under the hypotheses of `continuous_kpSectionAverageIntegrand`. -/
theorem integrable_kpSectionAverageIntegrand (hH : ∀ a ∈ H, ∀ b ∈ H, a * b = b * a)
    {f : E → ℂ} (hf : ∀ s : H, (s : E) ∈ S → ∀ e, f (s * e) = kpSectionFactor p H hB χ s * f e)
    (hfc : Continuous f) (hχ : Continuous χ)
    (hδ : Continuous fun h : H => (borelHalfModulus p ⟨h, hB h.2⟩ : ℂ)) (g : E)
    [CompactSpace (H ⧸ S.subgroupOf H)] [MeasurableSpace (H ⧸ S.subgroupOf H)]
    [BorelSpace (H ⧸ S.subgroupOf H)] (μ : Measure (H ⧸ S.subgroupOf H)) [IsFiniteMeasure μ] :
    Integrable (kpSectionAverageIntegrand p H S hB χ f g) μ :=
  (continuous_kpSectionAverageIntegrand hH hf hfc hχ hδ g).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

end Topology

end Averages

end Langlands.KazhdanPatterson
