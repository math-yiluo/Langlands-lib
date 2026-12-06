import Langlands.Analysis.Local.QuotientWeilKernel
import Langlands.Analysis.Local.CentralQuotientOrbitalMeasure
import Mathlib.Probability.Kernel.Composition.IntegralCompProd

/-!
# Unfolding integrals over a group along its centre

For a locally compact, second countable Hausdorff group `G` with centre `Z`, a measure `μ` on
`G` finite on compact sets, a right-invariant s-finite measure `μZ` on `Z` finite on compact
sets and a measure `νZ` on `Z \ G` compatible with them (`IsCompatible`), the image `μ̄` of
`νZ` on `G / Z` under the inversion homeomorphism satisfies, when it is inversion invariant,
`∫_G Ψ dμ = ∫_{G/Z} ∫_Z Ψ(z · out q) dμZ(z) dμ̄(q)` for every strongly measurable integrable
`Ψ`, where `out q` is a representative of the coset `q`
(`integral_eq_integral_centralQuotient_out`). The module also records how the representatives
of a conjugate coset differ from the conjugate representatives
(`exists_center_conj_out`). See the paired Markdown.
-/

noncomputable section

namespace Langlands.QuotientIntegration

open MeasureTheory ProbabilityTheory Langlands.Induction

section Representatives

variable {G : Type*} [Group G]

/-- The representative of `g x g⁻¹` in `G / Z` is the conjugate of the representative of `x` by
the representative of `g`, up to a central factor. -/
theorem exists_center_conj_out (g x : G ⧸ Subgroup.center G) :
    ∃ z : Subgroup.center G,
      Quotient.out (g * x * g⁻¹) =
        Quotient.out g * Quotient.out x * (Quotient.out g)⁻¹ * z.val := by
  have h : g * x * g⁻¹ = (QuotientGroup.mk (Quotient.out g * Quotient.out x *
      (Quotient.out g)⁻¹) : G ⧸ Subgroup.center G) := by
    rw [QuotientGroup.mk_mul, QuotientGroup.mk_mul, QuotientGroup.mk_inv,
      QuotientGroup.out_eq', QuotientGroup.out_eq']
  rw [h]
  exact QuotientGroup.mk_out_eq_mul _ _

/-- The representative of the coset of `y` is `y` times a central element. -/
theorem exists_center_out_mk (y : G) :
    ∃ z : Subgroup.center G,
      Quotient.out (QuotientGroup.mk y : G ⧸ Subgroup.center G) = y * z.val :=
  QuotientGroup.mk_out_eq_mul _ y

/-- A function invariant under multiplication by central elements takes the same value at the
representative of `g x g⁻¹` and at the conjugate of the representative of `x` by that of
`g`. -/
theorem conj_out_eq_of_center_invariant {A : Type*} (Φ : G → A)
    (hΦ : ∀ (z : Subgroup.center G) (y : G), Φ (y * z.val) = Φ y)
    (g x : G ⧸ Subgroup.center G) :
    Φ (Quotient.out (g * x * g⁻¹)) =
      Φ (Quotient.out g * Quotient.out x * (Quotient.out g)⁻¹) := by
  obtain ⟨z, hz⟩ := exists_center_conj_out g x
  rw [hz, hΦ]

/-- A function invariant under multiplication by central elements takes the value `Φ y` at the
representative of the coset of `y`. -/
theorem out_mk_eq_of_center_invariant {A : Type*} (Φ : G → A)
    (hΦ : ∀ (z : Subgroup.center G) (y : G), Φ (y * z.val) = Φ y) (y : G) :
    Φ (Quotient.out (QuotientGroup.mk y : G ⧸ Subgroup.center G)) = Φ y := by
  obtain ⟨z, hz⟩ := exists_center_out_mk y
  rw [hz, hΦ]

end Representatives

section Unfolding

/-- The centre of a Hausdorff group with continuous multiplication is closed. -/
theorem isClosed_center {G : Type*} [Group G] [TopologicalSpace G] [ContinuousMul G]
    [T2Space G] : IsClosed (Subgroup.center G : Set G) := by
  rw [Subgroup.coe_center, ← Set.centralizer_univ]
  exact Set.isClosed_centralizer _

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [T2Space G] [LocallyCompactSpace G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]
  [MeasurableSpace (LeftQuotient (Subgroup.center G))]
  [BorelSpace (LeftQuotient (Subgroup.center G))]
  [MeasurableSpace (G ⧸ Subgroup.center G)] [BorelSpace (G ⧸ Subgroup.center G)]

/-- **Unfolding along the centre.** Let `μ` be a measure on `G` finite on compact sets, `μZ` a
right-invariant s-finite measure on the centre `Z` finite on compact sets, and `νZ` a measure
on `Z \ G` compatible with `μ` and `μZ` (`IsCompatible`). Suppose that the image `μ̄` of `νZ`
on `G / Z` under the inversion homeomorphism `quotientInversion` is inversion invariant. For a
strongly measurable `Ψ` integrable for `μ`, the function `q ↦ ∫_Z Ψ(z · out q) dμZ` is integrable for `μ̄` and its integral is `∫_G Ψ dμ`. -/
theorem integral_eq_integral_centralQuotient_out
    (μ : Measure G) [IsFiniteMeasureOnCompacts μ]
    (μZ : Measure (Subgroup.center G)) [IsFiniteMeasureOnCompacts μZ] [SFinite μZ]
    [μZ.IsMulRightInvariant]
    (νZ : Measure (LeftQuotient (Subgroup.center G)))
    (hνZ : IsCompatible (Subgroup.center G) μ μZ νZ)
    [(Measure.map (quotientInversion (Subgroup.center G)) νZ).IsInvInvariant]
    (Ψ : G → ℂ) (hΨm : StronglyMeasurable Ψ) (hΨ : Integrable Ψ μ) :
    Integrable (fun q : G ⧸ Subgroup.center G =>
        ∫ z, Ψ (z.val * Quotient.out q) ∂μZ)
      (Measure.map (quotientInversion (Subgroup.center G)) νZ) ∧
    ∫ g, Ψ g ∂μ = ∫ q, (∫ z, Ψ (z.val * Quotient.out q) ∂μZ)
      ∂(Measure.map (quotientInversion (Subgroup.center G)) νZ) := by
  classical
  let Z := Subgroup.center G
  let e := quotientInversion Z
  let μQ : Measure (G ⧸ Z) := Measure.map e νZ
  have hZc : IsClosed (Z : Set G) := isClosed_center
  let κ := orbitKernel Z hZc μZ
  have hκ : κ ∘ₘ νZ = μ := orbitKernel_comp Z hZc μZ μ νZ hνZ
  have hΨκ : Integrable Ψ (κ ∘ₘ νZ) := by rw [hκ]; exact hΨ
  let I : LeftQuotient Z → ℂ := fun q => ∫ g, Ψ g ∂κ q
  have hIint : Integrable I νZ := by
    have h := hΨκ
    rw [Measure.comp_eq_comp_const_apply] at h
    have h2 := MeasureTheory.Integrable.integral_comp h
    simpa only [Kernel.const_apply] using h2
  have hIval : ∫ g, Ψ g ∂μ = ∫ q, I q ∂νZ := by
    have h := hΨ
    rw [← hκ, Measure.comp_eq_comp_const_apply] at h ⊢
    simpa only [Kernel.const_apply] using Kernel.integral_comp h
  -- The fibre integral `F g = ∫_Z Ψ(z g) dμZ`.
  let Fg : G → ℂ := fun g => ∫ z, Ψ (z.val * g) ∂μZ
  have hImk : ∀ g : G, I (Quotient.mk _ g) = Fg g := by
    intro g
    change ∫ x, Ψ x ∂κ (Quotient.mk _ g) = _
    rw [show κ (Quotient.mk _ g) = _ from orbitKernel_mk Z hZc μZ g,
      integral_map_of_stronglyMeasurable (continuous_subtype_val.mul_const g).measurable hΨm]
  have hFinv : ∀ (z : Z) (g : G), Fg (z.val * g) = Fg g := by
    intro z g
    change ∫ w, Ψ (w.val * (z.val * g)) ∂μZ = ∫ w, Ψ (w.val * g) ∂μZ
    have h := integral_mul_right_eq_self (μ := μZ) (fun w : Z => Ψ (w.val * g)) z
    simpa only [Subgroup.coe_mul, mul_assoc] using h
  have hFinv' : ∀ (z : Z) (g : G), Fg (g * z.val) = Fg g := by
    intro z g
    rw [Subgroup.mem_center_iff.mp z.property g, hFinv]
  let J : G ⧸ Z → ℂ := fun q => ∫ z, Ψ (z.val * Quotient.out q) ∂μZ
  have hJmk : ∀ g : G, J (QuotientGroup.mk g) = Fg g :=
    out_mk_eq_of_center_invariant Fg hFinv'
  have hdesc : descend Z Fg hFinv = I := by
    funext q
    induction q using Quotient.inductionOn with
    | h g => rw [descend_mk, hImk]
  have hval : ∫ q, I q ∂νZ = ∫ q, J q ∂μQ := by
    rw [← hdesc]
    exact integral_descend_eq_integral_map_quotientInversion Fg hFinv J hJmk
  refine ⟨?_, hIval.trans hval⟩
  -- Integrability: `J (q⁻¹)` is `I` transported by the inversion homeomorphism.
  let K : G ⧸ Z → ℂ := fun q => I (e.symm q)
  have hKint : Integrable K μQ := by
    have hm : (Measure.map e νZ) = Measure.map e.toMeasurableEquiv νZ := rfl
    change Integrable K (Measure.map e νZ)
    rw [hm, integrable_map_equiv]
    change Integrable (fun q => I (e.symm (e q))) νZ
    simpa only [Homeomorph.symm_apply_apply] using hIint
  have hKJ : ∀ q, K q⁻¹ = J q := by
    intro q
    induction q using QuotientGroup.induction_on with
    | H g =>
      change I (e.symm (QuotientGroup.mk g)⁻¹) = J (QuotientGroup.mk g)
      rw [← QuotientGroup.mk_inv, quotientInversion_symm_mk, inv_inv, hJmk]
      change I (Quotient.mk _ g) = Fg g
      exact hImk g
  have := hKint.comp_inv
  simpa only [hKJ] using this

end Unfolding

end Langlands.QuotientIntegration
