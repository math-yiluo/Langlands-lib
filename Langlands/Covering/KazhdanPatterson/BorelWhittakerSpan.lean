import Langlands.Covering.KazhdanPatterson.KPEisensteinWhittakerUniformReduction

/-! # Linearity of the Whittaker coefficient on continuous automorphic functions

On a cover `E` of `GL_r(𝔸_K)` with a lift `s` of the rational points, the Whittaker coefficient
`borelWhittakerCoefficient U ψ` is additive and homogeneous on the continuous functions left
invariant under `s(GL_r(K))`. Hence it vanishes on the span of any set of such functions on which
it vanishes.
-/

noncomputable section

set_option autoImplicit false

namespace Langlands.KazhdanPatterson

open _root_.MeasureTheory Langlands.Global Langlands.GeneralLinear
open Langlands.Covering.GenuineAutomorphic
open NumberField

universe u v

section Submodule

variable {K : Type u} [Field K] {r : ℕ} {E : Type v} [Group E]
  [TopologicalSpace E]

/-- The continuous functions `φ : E → ℂ` left invariant under the lift `s` of the rational points:
`φ (s γ * e) = φ e` for all `γ` and `e`. -/
def continuousRationalInvariantFunctions (s : RationalGL K r →* E) : Submodule ℂ (E → ℂ) where
  carrier := {φ | Continuous φ ∧ ∀ γ e, φ (s γ * e) = φ e}
  add_mem' := fun ha hb =>
    ⟨ha.1.add hb.1, fun γ e => by simp only [Pi.add_apply, ha.2 γ e, hb.2 γ e]⟩
  zero_mem' := ⟨continuous_const, fun _ _ => rfl⟩
  smul_mem' := fun c _ ha =>
    ⟨ha.1.const_smul c, fun γ e => by simp only [Pi.smul_apply, ha.2 γ e]⟩

theorem mem_continuousRationalInvariantFunctions {s : RationalGL K r →* E} {φ : E → ℂ} :
    φ ∈ continuousRationalInvariantFunctions s ↔ Continuous φ ∧ ∀ γ e, φ (s γ * e) = φ e :=
  Iff.rfl

end Submodule

section Domain

variable {K : Type u} [Field K] [NumberField K] {r : ℕ} {E : Type v} [Group E] [TopologicalSpace E]
  [ContinuousMul E]

private local instance : MeasurableSpace (Adeles K) := borel _
private local instance : BorelSpace (Adeles K) := ⟨rfl⟩
private local instance : MeasurableSpace (FullUpper (Adeles K) r) := borel _
private local instance : BorelSpace (FullUpper (Adeles K) r) := ⟨rfl⟩

/-- For a continuous lift `l` of `N(𝔸_K)` and a continuous `Φ`, the integrand
`x ↦ Φ(l(x) g) ψ(-∑ᵢ x_{i,i+1})` of `borelWhittakerDomainIntegral` is integrable on the
fundamental domain, which lies in a compact set and has measure one. -/
theorem integrableOn_borelWhittakerDomainIntegrand (l : upperUnipotent r (Adeles K) →* E)
    (hc : Continuous l) (ψ : AddChar (Adeles K) Circle) (hψ : Continuous ψ)
    (μ : Measure (Adeles K)) (hμ : IsCovolumeOneAdeleHaar μ) {Φ : E → ℂ} (hΦ : Continuous Φ)
    (g : E) :
    IntegrableOn (fun x : FullUpper (Adeles K) r =>
        Φ (l x.val * g) * ((ψ (-simpleRootEntrySum x.val.val.val) : Circle) : ℂ))
      (patternAdeleDomain K fullUpperPattern fullUpperTransitive)
      (patternAdeleMeasure K fullUpperPattern fullUpperTransitive μ) := by
  set D := patternAdeleDomain K fullUpperPattern fullUpperTransitive (r := r)
  set m₀ := patternAdeleMeasure K fullUpperPattern fullUpperTransitive (r := r) μ with hm₀
  obtain ⟨C₀, hC₀c, hDC₀⟩ := patternAdeleDomain_subset_compact K fullUpperPattern
    fullUpperTransitive (r := r)
  have hψc : Continuous fun x : FullUpper (Adeles K) r =>
      ((ψ (-simpleRootEntrySum x.val.val.val) : Circle) : ℂ) := by
    refine continuous_subtype_val.comp (hψ.comp (continuous_neg.comp ?_))
    exact continuous_simpleRootEntrySum.comp
      (Units.continuous_val.comp (continuous_subtype_val.comp continuous_subtype_val))
  have hFc : Continuous fun x : FullUpper (Adeles K) r =>
      Φ (l x.val * g) * ((ψ (-simpleRootEntrySum x.val.val.val) : Circle) : ℂ) :=
    (hΦ.comp ((hc.comp continuous_subtype_val).mul continuous_const)).mul hψc
  have : IsFiniteMeasure (m₀.restrict D) := by
    refine isFiniteMeasure_restrict.mpr ?_
    rw [hm₀, patternAdeleMeasure_domain K _ _ μ hμ]
    exact ENNReal.one_ne_top
  obtain ⟨M, hM⟩ := hC₀c.exists_bound_of_continuousOn hFc.continuousOn
  refine Integrable.of_bound hFc.aestronglyMeasurable M ?_
  exact (ae_restrict_iff' (measurableSet_patternAdeleDomain K _ _)).mpr
    (Filter.Eventually.of_forall fun x hx => hM x (hDC₀ hx))

/-- The domain integral is additive on continuous functions. -/
theorem borelWhittakerDomainIntegral_add (l : upperUnipotent r (Adeles K) →* E)
    (hc : Continuous l) (ψ : AddChar (Adeles K) Circle) (hψ : Continuous ψ)
    (μ : Measure (Adeles K)) (hμ : IsCovolumeOneAdeleHaar μ) {Φ₁ Φ₂ : E → ℂ}
    (hΦ₁ : Continuous Φ₁) (hΦ₂ : Continuous Φ₂) (g : E) :
    borelWhittakerDomainIntegral l ψ μ (Φ₁ + Φ₂) g =
      borelWhittakerDomainIntegral l ψ μ Φ₁ g + borelWhittakerDomainIntegral l ψ μ Φ₂ g := by
  unfold borelWhittakerDomainIntegral
  rw [← integral_add (integrableOn_borelWhittakerDomainIntegrand l hc ψ hψ μ hμ hΦ₁ g)
    (integrableOn_borelWhittakerDomainIntegrand l hc ψ hψ μ hμ hΦ₂ g)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  simp only [Pi.add_apply, add_mul]

end Domain

section Cover

variable {K : Type u} [Field K] [NumberField K] [CompactSpace (AdeleQuotient K)] {r : ℕ}
  {E : Type v} [Group E] [TopologicalSpace E] [ContinuousMul E] {p : E →* AdelicGL K r}
  {s : RationalGL K r →* E} (U : UnipotentLiftFamily p s) (l : upperUnipotent r (Adeles K) →* E)
  (hc : Continuous l) (hl : IsCompatibleBorelLift U l)
  (hlrat : ∀ x : upperUnipotent r K, l (rationalUpperUnipotent x) = s x.val)
  (ψ : AddChar (Adeles K) Circle) (hψ : Continuous ψ)
  (hψK : ∀ a : K, ψ (algebraMap K (Adeles K) a) = 1)

include hc hl hlrat hψ hψK

/-- On a continuous function left invariant under `s`, the Whittaker coefficient is the domain
integral for every covolume-one Haar measure. -/
theorem borelWhittakerCoefficient_eq_borelWhittakerDomainIntegral
    {φ : E → ℂ} (hφ : φ ∈ continuousRationalInvariantFunctions s)
    (μ : @Measure (Adeles K) (borel (Adeles K))) (hμ : IsCovolumeOneAdeleHaar μ) (g : E) :
    borelWhittakerCoefficient U ψ φ g = borelWhittakerDomainIntegral l ψ μ φ g := by
  let : MeasurableSpace (Adeles K) := borel _
  exact borelWhittakerCoefficient_eq_patternIntegral U l ψ hψ hψK φ μ hμ hc hφ.1 hl hlrat
    (fun x g => by rw [hlrat, hφ.2]) g

/-- The Whittaker coefficient is additive on continuous functions left invariant under `s`. -/
theorem borelWhittakerCoefficient_add {φ₁ φ₂ : E → ℂ}
    (h₁ : φ₁ ∈ continuousRationalInvariantFunctions s)
    (h₂ : φ₂ ∈ continuousRationalInvariantFunctions s) :
    borelWhittakerCoefficient U ψ (φ₁ + φ₂) =
      borelWhittakerCoefficient U ψ φ₁ + borelWhittakerCoefficient U ψ φ₂ := by
  obtain ⟨μ, hμ⟩ := exists_isCovolumeOneAdeleHaar K
  let : MeasurableSpace (Adeles K) := borel _
  funext g
  rw [Pi.add_apply,
    borelWhittakerCoefficient_eq_borelWhittakerDomainIntegral U l hc hl hlrat ψ hψ hψK
      (add_mem h₁ h₂) μ hμ g,
    borelWhittakerCoefficient_eq_borelWhittakerDomainIntegral U l hc hl hlrat ψ hψ hψK h₁ μ hμ g,
    borelWhittakerCoefficient_eq_borelWhittakerDomainIntegral U l hc hl hlrat ψ hψ hψK h₂ μ hμ g]
  exact borelWhittakerDomainIntegral_add l hc ψ hψ μ hμ h₁.1 h₂.1 g

/-- The Whittaker coefficient is homogeneous on continuous functions left invariant under `s`. -/
theorem borelWhittakerCoefficient_smul {φ : E → ℂ}
    (hφ : φ ∈ continuousRationalInvariantFunctions s) (a : ℂ) :
    borelWhittakerCoefficient U ψ (a • φ) = a • borelWhittakerCoefficient U ψ φ := by
  obtain ⟨μ, hμ⟩ := exists_isCovolumeOneAdeleHaar K
  let : MeasurableSpace (Adeles K) := borel _
  funext g
  rw [Pi.smul_apply,
    borelWhittakerCoefficient_eq_borelWhittakerDomainIntegral U l hc hl hlrat ψ hψ hψK
      (Submodule.smul_mem _ a hφ) μ hμ g,
    borelWhittakerCoefficient_eq_borelWhittakerDomainIntegral U l hc hl hlrat ψ hψ hψK hφ μ hμ g]
  exact borelWhittakerDomainIntegral_const_mul l ψ μ a φ g

/-- Let `S` be a set of continuous functions left invariant under `s`, each with vanishing
Whittaker coefficient. Then every function in the span of `S` has vanishing Whittaker
coefficient. -/
theorem borelWhittakerCoefficient_eq_zero_of_mem_span {S : Set (E → ℂ)}
    (hS : S ⊆ continuousRationalInvariantFunctions s)
    (hS0 : ∀ φ ∈ S, borelWhittakerCoefficient U ψ φ = 0) {φ : E → ℂ}
    (hφ : φ ∈ Submodule.span ℂ S) :
    borelWhittakerCoefficient U ψ φ = 0 := by
  have hle : Submodule.span ℂ S ≤ continuousRationalInvariantFunctions s :=
    Submodule.span_le.mpr hS
  induction hφ using Submodule.span_induction with
  | mem x hx => exact hS0 x hx
  | zero =>
    have h0 := borelWhittakerCoefficient_smul U l hc hl hlrat ψ hψ hψK
      (zero_mem (continuousRationalInvariantFunctions s)) 0
    rwa [zero_smul, zero_smul] at h0
  | add x y hx hy ihx ihy =>
    rw [borelWhittakerCoefficient_add U l hc hl hlrat ψ hψ hψK (hle hx) (hle hy), ihx, ihy,
      add_zero]
  | smul a x hx ihx =>
    rw [borelWhittakerCoefficient_smul U l hc hl hlrat ψ hψ hψK (hle hx), ihx, smul_zero]

end Cover

end Langlands.KazhdanPatterson
