import Batteries.Tactic.OpenPrivate
import Langlands.Representation.RealReductive.UnitaryCartan.StableLimitReduction
import Langlands.Representation.RealReductive.UnitaryCartan.TorusSchurCompleteness
import Langlands.Representation.RealReductive.UnitaryNormalizedOrbital

/-!
# Integration over the regular compact torus in angle coordinates

For `G = productUnitaryGroup ι n p` and a regular torus point `t_{θ₀}`, this file expresses a
Haar measure of trace density `c` on the centralizer of `t_{θ₀}` through the angle coordinates
on the period box `[0, 2π)^{ι × Fin n}`, defines the stable orbital integral on the diagonal
torus by an explicit formula in the group integrals of the Weyl translates, and proves the
Weyl symmetrization of integrals over the box.
-/

open Filter Function MeasureTheory MeasureTheory.Measure Set Real
open Langlands.TraceFormula
open scoped ContDiff Topology ENNReal NNReal

noncomputable section

namespace Langlands.RealReductive

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ℕ}

local notation "E" => TorusAngles ι n
local notation "W" => UnitaryWeylGroup ι n
local notation "V" => vandermonde ι n
local notation "K" p:max =>
  (Nat.card (Subtype fun w : W => w ∈ signatureWeylSubgroup (n := n) p) : ℂ)

local instance torusIntegrationTwoPiPos : Fact (0 < 2 * π) := ⟨Real.two_pi_pos⟩

section Box

variable (ι n)

/-- The classes modulo `2π` of the angle coordinates. -/
def torusAngleClass (θ : E) : ι × Fin n → AddCircle (2 * π) := fun r => (θ r : AddCircle (2 * π))

omit [DecidableEq ι] in
theorem measurePreserving_torusAngleClass :
    MeasurePreserving (torusAngleClass ι n) (volume.restrict (unitaryAngleBox ι n)) volume := by
  have h1 : (volume.restrict (unitaryAngleBox ι n) : Measure E) =
      Measure.pi fun _ => volume.restrict (Ioc 0 (0 + 2 * π)) := by
    rw [unitaryAngleBox, volume_pi, Measure.restrict_pi_pi]
    congr 1
    funext r
    rw [zero_add]
    exact Measure.restrict_congr_set Ico_ae_eq_Ioc
  rw [h1]
  exact measurePreserving_pi _ (fun _ => volume)
    (fun _ => AddCircle.measurePreserving_mk (2 * π) 0)

variable {ι n}

/-- The coordinate permutation `(i, k) ↦ (i, w_i k)` of a Weyl element. -/
def weylIndexEquiv (w : W) : ι × Fin n ≃ ι × Fin n := Equiv.prodShear (Equiv.refl ι) w

/-- The Weyl permutation of the angles, as a measurable equivalence. -/
def permuteUnitaryAnglesEquiv (w : W) : E ≃ᵐ E :=
  MeasurableEquiv.piCongrLeft (fun _ : ι × Fin n => ℝ) (weylIndexEquiv w).symm

omit [Fintype ι] [DecidableEq ι] in
theorem coe_permuteUnitaryAnglesEquiv (w : W) :
    (permuteUnitaryAnglesEquiv w : E → E) = permuteUnitaryAngles w := by
  funext θ a
  obtain ⟨b, rfl⟩ := (weylIndexEquiv w).symm.surjective a
  rw [permuteUnitaryAnglesEquiv, MeasurableEquiv.piCongrLeft_apply_apply]
  simp [permuteUnitaryAngles, weylIndexEquiv, Equiv.prodShear]

omit [DecidableEq ι] in
theorem measurePreserving_permuteUnitaryAngles (w : W) :
    MeasurePreserving (permuteUnitaryAngles w) (volume : Measure E) volume := by
  rw [← coe_permuteUnitaryAnglesEquiv]
  exact volume_measurePreserving_piCongrLeft (fun _ : ι × Fin n => ℝ) _

omit [Fintype ι] [DecidableEq ι] in
theorem permuteUnitaryAngles_mem_unitaryAngleBox_iff (w : W) (θ : E) :
    permuteUnitaryAngles w θ ∈ unitaryAngleBox ι n ↔ θ ∈ unitaryAngleBox ι n := by
  simp only [unitaryAngleBox, Set.mem_pi, Set.mem_univ, true_implies, permuteUnitaryAngles]
  constructor
  · intro h r
    obtain ⟨b, hb⟩ := (weylIndexEquiv w).surjective r
    have := h b
    rw [← hb]
    simpa [weylIndexEquiv, Equiv.prodShear] using this
  · intro h r
    exact h _

omit [Fintype ι] [DecidableEq ι] in
theorem preimage_permuteUnitaryAngles_unitaryAngleBox (w : W) :
    permuteUnitaryAngles w ⁻¹' unitaryAngleBox ι n = unitaryAngleBox ι n :=
  Set.ext fun θ => permuteUnitaryAngles_mem_unitaryAngleBox_iff w θ

omit [Fintype ι] [DecidableEq ι] in
/-- Two angle families in the period box with the same torus point are equal. -/
theorem eq_of_torusPoint_eq_of_mem_unitaryAngleBox (p : ι → ℕ) {θ ψ : E}
    (hθ : θ ∈ unitaryAngleBox ι n) (hψ : ψ ∈ unitaryAngleBox ι n)
    (h : torusPoint ι n p θ = torusPoint ι n p ψ) : θ = ψ := by
  funext r
  have h1 : Circle.exp (θ r) = Circle.exp (ψ r) := by
    rw [torusPoint_eq_circleTorusHom, torusPoint_eq_circleTorusHom] at h
    have h2 := congrArg (fun g : productUnitaryGroup ι n p => unitaryMatrices ι n p g) h
    simp only [unitaryMatrices_circleTorusHom] at h2
    exact congrFun (circleMatrices_injective h2) r
  have hθr := hθ r (Set.mem_univ _)
  have hψr := hψ r (Set.mem_univ _)
  have h3 : ((θ r : ℝ) : AddCircle (2 * π)) = (ψ r : AddCircle (2 * π)) := by
    apply AddCircle.injective_toCircle Real.two_pi_pos.ne'
    rw [AddCircle.toCircle_apply_mk, AddCircle.toCircle_apply_mk, div_self Real.two_pi_pos.ne',
      one_mul, one_mul, h1]
  have h4 := congrArg (AddCircle.equivIco (2 * π) 0) h3
  rw [AddCircle.equivIco_coe_eq (by simpa using hθr),
    AddCircle.equivIco_coe_eq (by simpa using hψr)] at h4
  exact congrArg Subtype.val h4

omit [Fintype ι] [DecidableEq ι] in
/-- Every class of angles has a representative in the period box. -/
theorem exists_mem_unitaryAngleBox_torusAngleClass (x : ι × Fin n → AddCircle (2 * π)) :
    ∃ θ ∈ unitaryAngleBox ι n, torusAngleClass ι n θ = x := by
  refine ⟨fun r => (AddCircle.equivIco (2 * π) 0 (x r) : ℝ), ?_, ?_⟩
  · intro r _
    have := (AddCircle.equivIco (2 * π) 0 (x r)).2
    simpa using this
  · funext r
    exact (AddCircle.equivIco (2 * π) 0).symm_apply_apply (x r) ▸ rfl

end Box

section Weyl

omit [DecidableEq ι] in
/-- The sign of a product of Weyl elements. -/
theorem unitaryWeylSign_mul (w v : W) :
    unitaryWeylSign (w * v) = unitaryWeylSign w * unitaryWeylSign v := by
  unfold unitaryWeylSign
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Pi.mul_apply, Equiv.Perm.sign_mul, Units.val_mul, Int.cast_mul]

/-- The Weyl-alternating sum of a family not depending on the Weyl element changes by the sign
under a Weyl permutation of the angles. -/
theorem unitaryWeylAlternatingSum_permute (Φ : E → ℂ) (w : W) (θ : E) :
    unitaryWeylAlternatingSum (fun _ => Φ) (permuteUnitaryAngles w θ) =
      unitaryWeylSign w * unitaryWeylAlternatingSum (fun _ => Φ) θ := by
  unfold unitaryWeylAlternatingSum
  rw [Finset.mul_sum]
  refine Fintype.sum_equiv (Equiv.mulLeft w) _ _ fun v => ?_
  simp only [permuteUnitaryAngles_mul, Equiv.coe_mulLeft, unitaryWeylSign_mul]
  rw [mul_inv, ← mul_assoc, ← mul_assoc, mul_inv_cancel₀ (unitaryWeylSign_ne_zero w), one_mul]

end Weyl

variable (p : ι → ℕ)
local notation "G" => productUnitaryGroup ι n p

section StableOrbital

/-- **The stable orbital integral on the diagonal torus**, written through the group integrals
of the Weyl translates: `(K_p V(θ))⁻¹ ∑_w sign(w)⁻¹ V(wθ) I(wθ) / (c (2π)^N)`, where
`I = torusOrbitGroupIntegral` and `K_p` is the order of the Weyl group of the signature. -/
def torusStableOrbital (μG : Measure G) (c : ℝ) (f : G → ℂ) (θ : E) : ℂ :=
  (K p * V θ)⁻¹ * unitaryWeylAlternatingSum (fun _ => unitaryNormalizedOrbital μG c f) θ

omit [DecidableEq ι] in
theorem card_signatureWeylSubgroup_ne_zero : K p ≠ 0 := by
  have : Nat.card (Subtype fun w : W => w ∈ signatureWeylSubgroup (n := n) p) ≠ 0 :=
    Nat.card_pos.ne'
  exact_mod_cast this

open private unitaryWeylAlternatingSum_eq_regular from Langlands.Representation.RealReductive.UnitaryCartan.StableLimitReduction

/-- At a regular torus point, `torusStableOrbital` is the stable orbital integral for every
choice of stable class measures. -/
theorem torusStableOrbital_eq {μG : Measure G} [IsMulLeftInvariant μG] {c : ℝ} (hc : 0 < c)
    {f : G → ℂ} (hf : IsTestFunction ι n p f) {θ : E} (hθ : V θ ≠ 0)
    (M : StableClassMeasures ι n p μG (torusPoint ι n p θ) c) :
    torusStableOrbital p μG c f θ = M.stableOrbitalIntegral f := by
  rw [torusStableOrbital, unitaryWeylAlternatingSum_eq_regular p
    (fun w θ hθ M => unitaryNormalizedOrbital_eq hc hf hθ M) hθ M]
  have hK := card_signatureWeylSubgroup_ne_zero (n := n) p
  field_simp

/-- `torusStableOrbital` is invariant under the Weyl permutations of the angles. -/
theorem torusStableOrbital_permute (μG : Measure G) (c : ℝ) (f : G → ℂ) (w : W) (θ : E) :
    torusStableOrbital p μG c f (permuteUnitaryAngles w θ) = torusStableOrbital p μG c f θ := by
  rw [torusStableOrbital, torusStableOrbital, unitaryWeylAlternatingSum_permute,
    vandermonde_permuteUnitaryAngles, mul_inv, mul_inv, mul_inv, ← mul_assoc, ← mul_assoc]
  by_cases hθ : V θ = 0
  · simp [hθ]
  · have hs := unitaryWeylSign_ne_zero w
    field_simp

/-- `torusStableOrbital` is smooth on the regular angles. -/
theorem contDiffOn_torusStableOrbital {μG : Measure G} [IsFiniteMeasureOnCompacts μG] (c : ℝ)
    {f : G → ℂ} (hf : IsTestFunction ι n p f) :
    ContDiffOn ℝ ∞ (torusStableOrbital p μG c f) {θ | V θ ≠ 0} := by
  have hreg : ∀ w : W, Set.MapsTo (permuteUnitaryAnglesLinear w) {θ : E | V θ ≠ 0}
      {θ | V θ ≠ 0} :=
    fun w θ hθ => (vandermonde_ne_zero_permute_iff w θ).mpr hθ
  have hsum : ContDiffOn ℝ ∞
      (unitaryWeylAlternatingSum (fun _ => unitaryNormalizedOrbital μG c f)) {θ | V θ ≠ 0} := by
    unfold unitaryWeylAlternatingSum
    refine ContDiffOn.sum fun w _ => contDiffOn_const.mul ?_
    exact (contDiffOn_unitaryNormalizedOrbital (μ := μG) (c := c) hf).comp
      (permuteUnitaryAnglesLinear w).contDiff.contDiffOn (hreg w)
  refine ContDiffOn.mul ?_ hsum
  exact ContDiffOn.inv (contDiffOn_const.mul contDiff_unitaryVandermonde.contDiffOn)
    fun θ hθ => mul_ne_zero (card_signatureWeylSubgroup_ne_zero (n := n) p) hθ

/-- `torusStableOrbital` depends only on the circle points `e^{iθ}`. -/
theorem torusStableOrbital_congr (μG : Measure G) (c : ℝ) (f : G → ℂ) {θ ψ : E}
    (h : ∀ r, circlePoint (θ r) = circlePoint (ψ r)) :
    torusStableOrbital p μG c f θ = torusStableOrbital p μG c f ψ := by
  have hV : ∀ θ ψ : E, (∀ r, circlePoint (θ r) = circlePoint (ψ r)) → V θ = V ψ := by
    intro θ ψ h
    simp only [vandermonde, h]
  have hN : ∀ θ ψ : E, (∀ r, circlePoint (θ r) = circlePoint (ψ r)) →
      unitaryNormalizedOrbital μG c f θ = unitaryNormalizedOrbital μG c f ψ := by
    intro θ ψ h
    simp only [unitaryNormalizedOrbital, torusOrbitGroupIntegral, hV θ ψ h,
      (torusPoint_eq_iff p θ ψ).2 fun i k => h (i, k)]
  rw [torusStableOrbital, torusStableOrbital, hV θ ψ h]
  congr 1
  unfold unitaryWeylAlternatingSum
  refine Finset.sum_congr rfl fun w _ => ?_
  exact congrArg _ (hN (permuteUnitaryAngles w θ) (permuteUnitaryAngles w ψ)
    fun r => h (r.1, w r.1 r.2))

end StableOrbital

section Centralizer

omit [Fintype ι] [DecidableEq ι] in
/-- The circle coordinates of the class of `θ` are the torus point of `θ`. -/
theorem torusCoordinates_torusAngleClass (θ₀ θ : E) :
    ((torusCoordinates ι n p θ₀ (torusAngleClass ι n θ) : G)) = torusPoint ι n p θ := by
  rw [torusPoint_eq_circleTorusHom (θ := θ)]
  change circleTorusHom ι n p _ = _
  congr 1
  funext r
  rw [torusAngleClass, AddCircle.toCircle_apply_mk, div_self Real.two_pi_pos.ne', one_mul]

/-- At a regular torus point, a Haar measure of trace density `c` on the centralizer is `c`
times the push-forward of the standard measure of `(ℝ/2πℤ)^{ι × Fin n}` by the circle
coordinates. -/
theorem OrbitMeasures.centralizer_eq_smul_map_torusCoordinates {μG : Measure G} {θ : E} {c : ℝ}
    (hθ : V θ ≠ 0) (M : OrbitMeasures ι n p μG (torusPoint ι n p θ) c) :
    M.centralizer = ENNReal.ofReal c • Measure.map (torusCoordinates ι n p θ) volume := by
  set H := pointCentralizer ι n p (torusPoint ι n p θ)
  let e := torusCoordinatesHomeomorph ι n p hθ
  have : CompactSpace H := e.compactSpace
  have : SecondCountableTopology H := e.symm.secondCountableTopology
  have := M.haar
  have hmeas : Measurable (torusCoordinates ι n p θ) :=
    (continuous_torusCoordinates ι n p θ).measurable
  set ν : Measure H := Measure.map (torusCoordinates ι n p θ) volume with hν
  have hνapply : ∀ A, MeasurableSet A → ν A = volume (torusCoordinates ι n p θ ⁻¹' A) :=
    fun A hA => Measure.map_apply hmeas hA
  have : IsFiniteMeasure ν :=
    ⟨by rw [hνapply _ MeasurableSet.univ]; exact measure_lt_top _ _⟩
  have : IsMulLeftInvariant ν := by
    constructor
    intro g
    obtain ⟨y, rfl⟩ := torusCoordinates_surjective ι n p hθ g
    ext A hA
    rw [Measure.map_apply (measurable_const_mul _) hA, hνapply _ (measurable_const_mul _ hA),
      hνapply _ hA]
    have : torusCoordinates ι n p θ ⁻¹'
        ((fun h => torusCoordinates ι n p θ y * h) ⁻¹' A) =
        (fun x => y + x) ⁻¹' (torusCoordinates ι n p θ ⁻¹' A) := by
      ext x
      simp only [Set.mem_preimage]
      rw [torusCoordinates_add]
    rw [this, measure_preimage_add]
  have hscal := isMulLeftInvariant_eq_smul ν M.centralizer
  set s := haarScalarFactor ν M.centralizer
  have hνs : ∀ A, ν A = s * M.centralizer A := fun A => by
    conv_lhs => rw [hscal]
    exact Measure.nnreal_smul_coe_apply _ _ _
  have hνuniv : ν Set.univ = ENNReal.ofReal ((2 * π) ^ (Fintype.card ι * n)) := by
    rw [hνapply _ MeasurableSet.univ, Set.preimage_univ, volume_univ_addCircle_pi ι n]
  have hcpos := M.density_pos_of_torusPoint ι n p hθ
  have hMuniv := M.centralizer_univ_torusPoint ι n p hθ
  have hX : (0 : ℝ) < (2 * π) ^ (Fintype.card ι * n) := pow_pos Real.two_pi_pos _
  have hsc : (s : ℝ) * c = 1 := by
    have h := congrArg ENNReal.toReal (hνs Set.univ)
    rw [hνuniv, hMuniv, ENNReal.toReal_mul, ENNReal.coe_toReal,
      ENNReal.toReal_ofReal hX.le, ENNReal.toReal_ofReal (mul_pos hcpos hX).le] at h
    have h2 : ((s : ℝ) * c - 1) * (2 * π) ^ (Fintype.card ι * n) = 0 := by linarith
    rcases mul_eq_zero.1 h2 with h3 | h3
    · linarith
    · exact absurd h3 hX.ne'
  ext A hA
  rw [Measure.smul_apply, smul_eq_mul, hνs A, ← mul_assoc]
  have : ENNReal.ofReal c * (s : ℝ≥0∞) = 1 := by
    rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul hcpos.le, mul_comm, hsc,
      ENNReal.ofReal_one]
  rw [this, one_mul]

/-- **Centralizer integrals in angle coordinates.** At a regular torus point `t_{θ₀}`, for a
Haar measure of trace density `c` on the centralizer and an a.e. strongly measurable `F`,
`∫ F = c ∫_{[0,2π)^{ι × Fin n}} F(t_θ) dθ`, where `t_θ` is taken in the centralizer. -/
theorem OrbitMeasures.integral_centralizer_eq_setIntegral_unitaryAngleBox {μG : Measure G}
    {θ₀ : E} {c : ℝ} (hθ₀ : V θ₀ ≠ 0) (M : OrbitMeasures ι n p μG (torusPoint ι n p θ₀) c)
    {F : pointCentralizer ι n p (torusPoint ι n p θ₀) → ℂ}
    (hF : AEStronglyMeasurable F M.centralizer) :
    ∫ u, F u ∂M.centralizer =
      c * ∫ θ in unitaryAngleBox ι n, F (torusCoordinates ι n p θ₀ (torusAngleClass ι n θ)) := by
  have hcpos := M.density_pos_of_torusPoint ι n p hθ₀
  have hmeas : Measurable (torusCoordinates ι n p θ₀) :=
    (continuous_torusCoordinates ι n p θ₀).measurable
  have hM := M.centralizer_eq_smul_map_torusCoordinates p hθ₀
  have hac : Measure.map (torusCoordinates ι n p θ₀) volume ≪ M.centralizer := by
    rw [hM]
    exact Measure.absolutelyContinuous_smul (by simpa using hcpos)
  have hF' : AEStronglyMeasurable F (Measure.map (torusCoordinates ι n p θ₀) volume) :=
    hF.mono_ac hac
  have hT := measurePreserving_torusAngleClass ι n
  rw [hM, integral_smul_measure, ENNReal.toReal_ofReal hcpos.le, integral_map hmeas.aemeasurable hF',
    ← hT.map_eq, integral_map hT.measurable.aemeasurable]
  · rfl
  · rw [hT.map_eq]
    exact hF'.comp_aemeasurable hmeas.aemeasurable

/-- Integrability transfers from the centralizer to the period box. -/
theorem OrbitMeasures.integrableOn_unitaryAngleBox_of_integrable {μG : Measure G}
    {θ₀ : E} {c : ℝ} (hθ₀ : V θ₀ ≠ 0) (M : OrbitMeasures ι n p μG (torusPoint ι n p θ₀) c)
    {F : pointCentralizer ι n p (torusPoint ι n p θ₀) → ℂ} (hF : Integrable F M.centralizer) :
    IntegrableOn (fun θ => F (torusCoordinates ι n p θ₀ (torusAngleClass ι n θ)))
      (unitaryAngleBox ι n) := by
  have hcpos := M.density_pos_of_torusPoint ι n p hθ₀
  have hmeas : Measurable (torusCoordinates ι n p θ₀) :=
    (continuous_torusCoordinates ι n p θ₀).measurable
  have hM := M.centralizer_eq_smul_map_torusCoordinates p hθ₀
  have hmap : Measure.map (torusCoordinates ι n p θ₀) volume =
      (ENNReal.ofReal c)⁻¹ • M.centralizer := by
    rw [hM, smul_smul, ENNReal.inv_mul_cancel (by simpa using hcpos) ENNReal.ofReal_ne_top,
      one_smul]
  have h1 : Integrable F (Measure.map (torusCoordinates ι n p θ₀) volume) := by
    rw [hmap]
    exact hF.smul_measure (ENNReal.inv_ne_top.2 (by simpa using hcpos))
  have h2 : Integrable (F ∘ torusCoordinates ι n p θ₀) volume :=
    (integrable_map_measure h1.aestronglyMeasurable hmeas.aemeasurable).1 h1
  have hT := measurePreserving_torusAngleClass ι n
  rw [← hT.map_eq] at h2
  exact (integrable_map_measure h2.aestronglyMeasurable hT.measurable.aemeasurable).1 h2

end Centralizer

section Symmetrization

/-- **Weyl symmetrization on the period box.** Let `Φ` be invariant under the Weyl
permutations and `Ũ` a set of angles such that, for every `θ` in the box with `Φ θ ≠ 0`,
exactly one Weyl translate of `θ` lies in `Ũ`. If `Φ` restricted to `Ũ` is integrable on the
box, then `Φ` is integrable on the box and `∫_box Φ = |W| ∫_box 1_Ũ Φ`. -/
theorem integrableOn_and_setIntegral_eq_card_mul {Φ : E → ℂ} {U : Set E}
    (hΦ : ∀ w θ, Φ (permuteUnitaryAngles w θ) = Φ θ)
    (huniq : ∀ θ ∈ unitaryAngleBox ι n, Φ θ ≠ 0 → ∃! w : W, permuteUnitaryAngles w θ ∈ U)
    (hint : IntegrableOn (U.indicator Φ) (unitaryAngleBox ι n)) :
    IntegrableOn Φ (unitaryAngleBox ι n) ∧
      ∫ θ in unitaryAngleBox ι n, Φ θ =
        (Fintype.card W : ℂ) * ∫ θ in unitaryAngleBox ι n, U.indicator Φ θ := by
  classical
  set B := unitaryAngleBox ι n
  have hB : MeasurableSet B :=
    MeasurableSet.univ_pi fun _ => measurableSet_Ico
  have hcomp : ∀ w : W,
      IntegrableOn (fun θ => U.indicator Φ (permuteUnitaryAngles w θ)) B := by
    intro w
    have hmp := measurePreserving_permuteUnitaryAngles (ι := ι) (n := n) w
    have hemb : MeasurableEmbedding (permuteUnitaryAngles (ι := ι) (n := n) w) := by
      rw [← coe_permuteUnitaryAnglesEquiv]
      exact (permuteUnitaryAnglesEquiv w).measurableEmbedding
    have := (hmp.integrableOn_comp_preimage hemb (f := U.indicator Φ) (s := B)).2 hint
    rwa [preimage_permuteUnitaryAngles_unitaryAngleBox] at this
  have hset : ∀ w : W, ∫ θ in B, U.indicator Φ (permuteUnitaryAngles w θ) =
      ∫ θ in B, U.indicator Φ θ := by
    intro w
    have hmp := measurePreserving_permuteUnitaryAngles (ι := ι) (n := n) w
    have hemb : MeasurableEmbedding (permuteUnitaryAngles (ι := ι) (n := n) w) := by
      rw [← coe_permuteUnitaryAnglesEquiv]
      exact (permuteUnitaryAnglesEquiv w).measurableEmbedding
    have := hmp.setIntegral_preimage_emb hemb (U.indicator Φ) B
    rwa [preimage_permuteUnitaryAngles_unitaryAngleBox] at this
  have hsum : ∀ θ ∈ B, Φ θ = ∑ w : W, U.indicator Φ (permuteUnitaryAngles w θ) := by
    intro θ hθ
    by_cases h0 : Φ θ = 0
    · rw [h0]
      refine (Finset.sum_eq_zero fun w _ => ?_).symm
      by_cases hw : permuteUnitaryAngles w θ ∈ U
      · rw [Set.indicator_of_mem hw, hΦ, h0]
      · rw [Set.indicator_of_notMem hw]
    · obtain ⟨w₀, hw₀, huniq'⟩ := huniq θ hθ h0
      rw [Finset.sum_eq_single w₀ (fun w _ hw => ?_) (fun h => absurd (Finset.mem_univ _) h),
        Set.indicator_of_mem hw₀, hΦ]
      rw [Set.indicator_of_notMem fun hU => hw (huniq' w hU)]
  have hint' : IntegrableOn (fun θ => ∑ w : W, U.indicator Φ (permuteUnitaryAngles w θ)) B :=
    integrable_finsetSum _ fun w _ => hcomp w
  have heq : Φ =ᵐ[volume.restrict B] fun θ => ∑ w : W, U.indicator Φ (permuteUnitaryAngles w θ) :=
    (ae_restrict_iff' hB).2 (Filter.Eventually.of_forall hsum)
  refine ⟨hint'.congr heq.symm, ?_⟩
  rw [integral_congr_ae heq, integral_finsetSum _ fun w _ => hcomp w]
  simp only [hset, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

end Symmetrization

end Langlands.RealReductive
