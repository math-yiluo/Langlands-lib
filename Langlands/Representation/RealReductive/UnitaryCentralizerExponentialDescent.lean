import Langlands.Representation.RealReductive.UnitaryCompactFiberIntegral
import Langlands.Representation.RealReductive.UnitaryExponentialOrbitalGerm

/-!
# Exponential descent to a unitary torus centralizer

A compact weight of fiber average one transfers the group integral at
nearby regular points to the reference centralizer. Translating the test
by the reference point and using the matrix exponential gives one
compactly supported smooth matrix test for that centralizer.
-/

open Filter Function Langlands.QuotientIntegration Langlands.TraceFormula
open MeasureTheory MeasureTheory.Measure Set Topology
open scoped CompactlySupported ContDiff Matrix.Norms.Operator Pointwise

namespace Langlands.RealReductive

noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ℕ} {p : ι → ℕ}

local notation "A" => ProductMatrices ι n
local notation "G" => productUnitaryGroup ι n p
local notation "Angles" => TorusAngles ι n
local notation "Z" γ:max => (pointCentralizer ι n p γ)

private theorem inv_eq_self_of_biInvariantHaar {H : Type*} [Group H]
    [TopologicalSpace H] [IsTopologicalGroup H] [T2Space H] [LocallyCompactSpace H]
    [MeasurableSpace H] [BorelSpace H] (η : Measure H)
    [IsHaarMeasure η] [IsMulRightInvariant η] [η.Regular] : η.inv = η := by
  let c := haarScalarFactor η.inv η
  have hc : η.inv = c • η := isMulLeftInvariant_eq_smul_of_regular η.inv η
  let K := Classical.choice (inferInstance : Nonempty (TopologicalSpace.PositiveCompacts H))
  let V : Set H := (K : Set H) ∪ (K : Set H)⁻¹
  have hV : IsCompact V := K.isCompact.union K.isCompact.inv
  have hpos : η V ≠ 0 :=
    ((measure_pos_of_nonempty_interior η K.interior_nonempty).trans_le
      (measure_mono subset_union_left)).ne'
  have hsymm : V⁻¹ = V := by simp [V, union_comm]
  have hmass := congrArg (fun μ : Measure H => μ V) hc
  rw [inv_apply, hsymm, Measure.smul_apply] at hmass
  change η V = (c : ENNReal) * η V at hmass
  have hc₁ : (c : ENNReal) = 1 :=
    (ENNReal.mul_left_inj hpos hV.measure_lt_top.ne).mp (hmass.symm.trans (one_mul _).symm)
  rw [hc, ENNReal.coe_eq_one.mp hc₁, one_smul]

omit [DecidableEq ι] in
private theorem continuous_of_unitaryTest {f : G → ℂ}
    (hf : IsTestFunction ι n p f) : Continuous f := by
  obtain ⟨_, F, hF, hFf⟩ := hf
  rw [show f = F ∘ unitaryMatrices ι n p from funext hFf]
  exact hF.continuous.comp isClosedEmbedding_unitaryMatrices.continuous

omit [DecidableEq ι] in
private theorem unitaryCentralizerAngleIntegral_eq_groupIntegral_of_weight
    {μ : Measure G} [IsHaarMeasure μ] {z : G} {θ : Angles}
    [LocallyCompactSpace G] [SecondCountableTopology G]
    (hZ : IsClosed (Z z : Set G))
    (η : Measure (Z z)) [IsHaarMeasure η] [IsMulRightInvariant η] (hη : η.Regular)
    {f : G → ℂ} (hf : IsTestFunction ι n p f) (b : C_c(G, ℝ))
    (hreg : vandermonde ι n θ ≠ 0)
    (hb : ∀ g, f (g⁻¹ * torusPoint ι n p θ * g) ≠ 0 →
      (∫ h : Z z, b (h.val * g) ∂η) = 1) :
    unitaryCentralizerAngleIntegral z η (unitaryCompactConjugationAverage μ b f) θ =
      torusOrbitGroupIntegral μ f θ := by
  let γ := torusPoint ι n p θ
  let φ : G → ℂ := fun g => f (g⁻¹ * γ * g)
  let : LocallyCompactSpace (Z z) := hZ.locallyCompactSpace
  let : SecondCountableTopology (Z z) := TopologicalSpace.Subtype.secondCountableTopology _
  let : η.Regular := hη
  have hφ : Continuous φ := (continuous_of_unitaryTest hf).comp
    ((continuous_inv.mul continuous_const).mul continuous_id)
  obtain ⟨K, hK, hsupp⟩ := exists_compact_unitary_orbit_support
    (S := {θ}) isCompact_singleton
    (fun y hy => (Set.mem_singleton_iff.mp hy).symm ▸ (unitaryVandermonde_ne_zero_iff θ).mp hreg) hf.1
  have hsub : tsupport φ ⊆ K := hsupp θ (by simp)
  let B (h : Z z) (g : G) : ℂ := b (h.val * g) • φ g
  have hB : Integrable (uncurry B) (η.prod μ) := by
    have hcont : Continuous (uncurry B) :=
      (b.continuous.comp ((continuous_subtype_val.comp continuous_fst).mul continuous_snd)).smul
        (hφ.comp continuous_snd)
    apply hcont.integrable_of_hasCompactSupport
    have hC : IsCompact ((Subtype.val : Z z → G) ⁻¹' (tsupport b * K⁻¹)) :=
      hZ.isClosedEmbedding_subtypeVal.isCompact_preimage (b.hasCompactSupport.mul hK.inv)
    apply HasCompactSupport.of_support_subset_isCompact (hC.prod hK)
    intro hg hhg
    have hbhg : b (hg.1.val * hg.2) ≠ 0 := fun h => hhg (by simp [uncurry, B, h])
    have hφg : φ hg.2 ≠ 0 := fun h => hhg (by simp [uncurry, B, h])
    have hgK := hsub (subset_tsupport φ hφg)
    refine ⟨?_, hgK⟩
    exact ⟨hg.1.val * hg.2, subset_tsupport b hbhg, hg.2⁻¹, by simpa using hgK, by simp⟩
  let : IsInvInvariant η := ⟨inv_eq_self_of_biInvariantHaar η⟩
  calc
    _ = ∫ h : Z z, unitaryCompactConjugationAverage μ b f (h.val * γ * h.val⁻¹) ∂η := by
      symm
      exact integral_inv_eq_self (fun h : Z z =>
        unitaryCompactConjugationAverage μ b f (h.val⁻¹ * γ * h.val)) η
    _ = ∫ h : Z z, ∫ g : G, B h g ∂μ ∂η := by
      apply integral_congr_ae (Eventually.of_forall fun h => ?_)
      unfold unitaryCompactConjugationAverage
      rw [← integral_mul_left_eq_self (fun g : G => b g • f (g⁻¹ * (h.val * γ * h.val⁻¹) * g)) h.val]
      apply integral_congr_ae (Eventually.of_forall fun g => ?_)
      dsimp [B, φ]
      rw [show (h.val * g)⁻¹ * (h.val * γ * h.val⁻¹) * (h.val * g) = g⁻¹ * γ * g by group]
    _ = ∫ g : G, ∫ h : Z z, B h g ∂η ∂μ := integral_integral_swap hB
    _ = _ := by
      apply integral_congr_ae (Eventually.of_forall fun g => ?_)
      rw [show (fun h : Z z => B h g) = (fun h : Z z => b (h.val * g) • φ g) from rfl,
        integral_smul_const]
      change (∫ h : Z z, b (h.val * g) ∂η) • φ g = φ g
      by_cases hg : φ g = 0
      · rw [hg, smul_zero]
      · rw [hb g hg, one_smul]

open scoped Matrix.Norms.Elementwise in
omit [DecidableEq ι] in
private theorem isTestFunction_leftTranslate (z : G) {W : G → ℂ}
    (hW : IsTestFunction ι n p W) : IsTestFunction ι n p (fun y => W (z * y)) := by
  obtain ⟨hK, F, hF, hFW⟩ := hW
  refine ⟨hK.comp_isClosedEmbedding (Homeomorph.mulLeft z).isClosedEmbedding, ?_⟩
  let L : A →L[ℝ] A :=
    LinearMap.toContinuousLinearMap (LinearMap.mul ℝ A (unitaryMatrices ι n p z))
  exact ⟨F ∘ L, hF.comp L.contDiff, fun y => hFW (z * y)⟩

/-- Integrate a matrix test on the conjugates of the imaginary diagonal by
the reference centralizer. -/
def unitaryCentralizerLieAngleIntegral (z : G) (η : Measure (Z z)) (F : A → ℂ)
    (x : Angles) : ℂ :=
  ∫ h : Z z, F (unitaryMatrices ι n p h.val⁻¹ * torusAngleMap ι n x *
    unitaryMatrices ι n p h.val) ∂η

/-- On regular angles near the reference point, the ambient group integral
agrees with a Lie-algebra integral over the reference centralizer. The
matrix test has the reference orbital integral as its value at zero. -/
theorem exists_unitaryCentralizerExponentialDescent {μ : Measure G} [IsHaarMeasure μ]
    {c : ℝ} {θ₀ : Angles} (Mz : OrbitMeasures ι n p μ (torusPoint ι n p θ₀) c)
    {f : G → ℂ} (hf : IsTestFunction ι n p f) :
    ∃ F : A → ℂ, ContDiff ℝ ∞ F ∧ HasCompactSupport F ∧
      F 0 = orbitalIntegral (torusPoint ι n p θ₀) Mz.quotient f ∧
      ∀ᶠ x in 𝓝 (0 : Angles), vandermonde ι n (θ₀ + x) ≠ 0 →
        unitaryCentralizerLieAngleIntegral (torusPoint ι n p θ₀) Mz.centralizer F x =
          torusOrbitGroupIntegral μ f (θ₀ + x) := by
  let z := torusPoint ι n p θ₀
  let d (θ : Angles) (i : ι) (k : Fin n) : ℂ := circlePoint (θ (i, k))
  have hd : Continuous d := continuous_pi fun i => continuous_pi fun k =>
    contDiff_circlePoint.continuous.comp (continuous_apply (i, k))
  have hdiag (θ : Angles) (i : ι) :
      unitaryMatrices ι n p (torusPoint ι n p θ) i = Matrix.diagonal (d θ i) := rfl
  obtain ⟨r, hr, hsep⟩ := exists_closedBall_separated_unitaryAngles θ₀
  let T := d '' Metric.closedBall θ₀ r
  have hT : IsCompact T := (isCompact_closedBall _ _).image hd
  have hθT : d θ₀ ∈ T := mem_image_of_mem _ (Metric.mem_closedBall_self hr.le)
  have hTsep : ∀ a ∈ T, ∀ i k l, d θ₀ i k ≠ d θ₀ i l → a i k ≠ a i l := by
    rintro _ ⟨θ, hθ, rfl⟩
    exact hsep θ hθ
  obtain ⟨K, hK, hsupp⟩ :=
    exists_compact_unitary_cluster_conjugators (hdiag θ₀) hT hTsep hf.1
  let : LocallyCompactSpace A := inferInstanceAs (LocallyCompactSpace (ι → Fin n → Fin n → ℂ))
  let : SecondCountableTopology A := inferInstanceAs (SecondCountableTopology (ι → Fin n → Fin n → ℂ))
  let : LocallyCompactSpace G := isClosedEmbedding_unitaryMatrices.locallyCompactSpace
  let : SecondCountableTopology G := isClosedEmbedding_unitaryMatrices.isEmbedding.secondCountableTopology
  have hZ : IsClosed (Z z : Set G) := by
    change IsClosed (twistedCentralizer (MonoidHom.id G) z : Set G)
    rw [twistedCentralizer_id]
    exact Set.isClosed_centralizer _
  let : LocallyCompactSpace (Z z) := hZ.locallyCompactSpace
  let : SecondCountableTopology (Z z) := TopologicalSpace.Subtype.secondCountableTopology _
  let : IsHaarMeasure Mz.centralizer := Mz.haar
  let : IsMulRightInvariant Mz.centralizer := Mz.rightInvariant
  let K₀ := Classical.choice (inferInstance : Nonempty (TopologicalSpace.PositiveCompacts (Z z)))
  let : Mz.centralizer.Regular :=
    regular_of_isMulLeftInvariant K₀.isCompact K₀.interior_nonempty K₀.isCompact.measure_lt_top.ne
  obtain ⟨b, _, hb⟩ := realQuotientCompactNormalization (Z z) hZ Mz.centralizer K hK
  let W := unitaryCompactConjugationAverage μ b f
  have hW : IsTestFunction ι n p W := isTestFunction_unitaryCompactConjugationAverage b hf
  have hWz : W z = orbitalIntegral z Mz.quotient f := by
    let w : G → ℂ := fun g => b g • f (g⁻¹ * z * g)
    have hw : Continuous w := b.continuous.smul
      ((continuous_of_unitaryTest hf).comp ((continuous_inv.mul continuous_const).mul continuous_id))
    change (∫ g, w g ∂μ) = ∫ q, twistedOrbitFunction (MonoidHom.id G) z f q ∂Mz.quotient
    rw [← Mz.compatible.integral_formula w hw b.hasCompactSupport.smul_right]
    apply integral_congr_ae (Eventually.of_forall fun q => ?_)
    induction q using Quotient.inductionOn with
    | h g =>
      rw [quotientAverage_mk, twistedOrbitFunction_mk, MonoidHom.id_apply]
      have hleft (h : Z z) : (h.val * g)⁻¹ * z * (h.val * g) = g⁻¹ * z * g :=
        twistedConj_left_mul (MonoidHom.id G) z h g
      simp only [w, hleft, integral_smul_const]
      by_cases hz : f (g⁻¹ * z * g) = 0
      · simp [hz]
      · rw [hb g (hsupp _ hθT z (hdiag θ₀) g (subset_tsupport f hz)), one_smul]
  obtain ⟨F, hF, hKF, hF₀, hnear⟩ :=
    exists_unitaryExponentialOrbitalTest (isTestFunction_leftTranslate z hW)
  refine ⟨F, hF, hKF, ?_, ?_⟩
  · rw [hF₀, mul_one, hWz]
  have hball : ∀ᶠ x : Angles in 𝓝 0, θ₀ + x ∈ Metric.closedBall θ₀ r := by
    filter_upwards [Metric.closedBall_mem_nhds (0 : Angles) hr] with x hx
    simpa [Metric.mem_closedBall, dist_eq_norm] using hx
  filter_upwards [hnear, hball] with x hx hbx hreg
  have hθ : torusPoint ι n p (θ₀ + x) = z * torusPoint ι n p x :=
    (torusPointHom ι n p).map_mul (Multiplicative.ofAdd θ₀) (Multiplicative.ofAdd x)
  have hshift :
      unitaryCentralizerLieAngleIntegral z Mz.centralizer F x =
        unitaryCentralizerAngleIntegral z Mz.centralizer W (θ₀ + x) := by
    apply integral_congr_ae (Eventually.of_forall fun h => ?_)
    rw [hx h.val, hθ]
    have hcomm : Commute h.val z :=
      Subgroup.mem_centralizer_singleton_iff.mp (by simpa only [twistedCentralizer_id] using h.2)
    congr 1
    calc
      z * (h.val⁻¹ * torusPoint ι n p x * h.val) =
          (z * h.val⁻¹) * torusPoint ι n p x * h.val := by simp only [mul_assoc]
      _ = (h.val⁻¹ * z) * torusPoint ι n p x * h.val := by rw [hcomm.inv_left.eq]
      _ = _ := by rw [mul_assoc h.val⁻¹ z]
  rw [hshift]
  apply unitaryCentralizerAngleIntegral_eq_groupIntegral_of_weight hZ Mz.centralizer
    (inferInstance : Mz.centralizer.Regular) hf b hreg
  intro g hg
  exact hb g (hsupp _ (mem_image_of_mem _ hbx) _ (hdiag _) g (subset_tsupport f hg))

end

end Langlands.RealReductive
