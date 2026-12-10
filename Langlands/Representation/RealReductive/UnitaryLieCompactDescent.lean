import Langlands.Representation.RealReductive.UnitaryBlockLieOrbital
import Langlands.Representation.RealReductive.UnitaryLieUniformDerivativeBounds

/-!
# Compact descent of unitary Lie orbital integrals

A compact conjugation average transfers the regular Lie orbital integral
near a torus angle to its reference centralizer. The same test works
throughout the neighborhood.
-/

open Filter Function Langlands.Analysis Langlands.QuotientIntegration Langlands.Shimura
  Langlands.TraceFormula
open Matrix MeasureTheory MeasureTheory.Measure Set Topology
open scoped CompactlySupported ContDiff Matrix.Norms.Operator Pointwise

namespace Langlands.RealReductive

noncomputable section

set_option autoImplicit false

variable {ι : Type*} [Fintype ι] {n : ℕ} {p : ι → ℕ}

local notation "A" => ProductMatrices ι n
local notation "G" => productUnitaryGroup ι n p
local notation "Angles" => TorusAngles ι n
local notation "Z" z:max => pointCentralizer ι n p z
local notation "Ad" => unitaryLieMatrixConjugation

private theorem unitaryLieConjugation_comp_apply (g h : G) (X : A) :
    Ad g (Ad h X) = Ad (h * g) X := by
  change unitaryMatricesHom g⁻¹ *
      (unitaryMatricesHom h⁻¹ * X * unitaryMatricesHom h) * unitaryMatricesHom g =
    unitaryMatricesHom (h * g)⁻¹ * X * unitaryMatricesHom (h * g)
  simp only [_root_.mul_inv_rev, map_mul]
  noncomm_ring

/-- Average the matrix test after conjugation against a compact weight. -/
def unitaryLieCompactConjugationAverage (μ : Measure G) (b : C_c(G, ℝ)) (F : A → ℂ) :
    A → ℂ :=
  fun X => ∫ g : G, b g • F (Ad g X) ∂μ

theorem contDiff_unitaryLieCompactConjugationAverage {μ : Measure G}
    [IsFiniteMeasureOnCompacts μ] (b : C_c(G, ℝ)) {F : A → ℂ} (hF : ContDiff ℝ ∞ F) :
    ContDiff ℝ ∞ (unitaryLieCompactConjugationAverage μ b F) := by
  let bC (g : G) : ℂ := b g
  have hbC : Continuous bC := Complex.continuous_ofReal.comp b.continuous
  have hs := (compactLinearParameterIntegral G A A μ (tsupport b) b.hasCompactSupport
    univ isOpen_univ univ isOpen_univ bC hbC Ad continuous_unitaryLieMatrixConjugation
    F hF.contDiffOn (fun _ _ _ _ => mem_univ _)).1
  have he : (fun X => ∫ g in tsupport b, bC g * F (Ad g X) ∂μ) =
      unitaryLieCompactConjugationAverage μ b F := by
    funext X
    change (∫ g in tsupport b, bC g * F (Ad g X) ∂μ) = ∫ g, b g • F (Ad g X) ∂μ
    simp only [bC, Complex.real_smul]
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro g hg
    rw [image_eq_zero_of_notMem_tsupport hg, Complex.ofReal_zero, zero_mul]
  rw [← he]
  exact contDiffOn_univ.mp hs

theorem hasCompactSupport_unitaryLieCompactConjugationAverage (μ : Measure G)
    (b : C_c(G, ℝ)) {F : A → ℂ} (hS : HasCompactSupport F) :
    HasCompactSupport (unitaryLieCompactConjugationAverage μ b F) := by
  let j (q : G × A) := Ad q.1⁻¹ q.2
  let K := j '' (tsupport b ×ˢ tsupport F)
  have hj : Continuous j :=
    (continuous_unitaryLieMatrixConjugation.comp (continuous_fst.inv)).clm_apply continuous_snd
  apply HasCompactSupport.of_support_subset_isCompact ((b.hasCompactSupport.prod hS).image hj)
  intro X hX
  by_contra hXK
  apply hX
  apply integral_eq_zero_of_ae
  apply Eventually.of_forall
  intro g
  change b g • F (Ad g X) = 0
  by_cases hg : g ∈ tsupport b
  · have hnot : Ad g X ∉ tsupport F := by
      intro h
      refine hXK ⟨(g, Ad g X), ⟨hg, h⟩, ?_⟩
      change Ad g⁻¹ (Ad g X) = X
      rw [unitaryLieConjugation_comp_apply, mul_inv_cancel]
      change unitaryMatricesHom (1 : G)⁻¹ * X * unitaryMatricesHom (1 : G) = X
      simp
    rw [image_eq_zero_of_notMem_tsupport hnot, smul_zero]
  · rw [image_eq_zero_of_notMem_tsupport hg, zero_smul]

private theorem hasCompactSupport_orbitalIntegrand {F : A → ℂ} (hS : HasCompactSupport F)
    {θ : Angles} (hθ : θ ∈ unitaryLieRegularAngles) :
    HasCompactSupport (fun g : G => F (Ad g (torusAngleMap ι n θ))) := by
  obtain ⟨s, hs⟩ := hS.isBounded.exists_norm_le
  let d (i : ι) (k : Fin n) : ℂ := (θ (i, k) : ℂ) * Complex.I
  have hd (i : ι) : Injective (d i) := by
    intro a b hab
    exact hθ i (by simpa [d] using congrArg Complex.im hab)
  obtain ⟨K, hK, hbound⟩ := exists_compact_unitaryLieMatrixConjugators (p := p) d hd s
  apply HasCompactSupport.of_support_subset_isCompact hK
  intro g hg
  exact (mem_of_mem_nhds hbound) g (hs _ (subset_tsupport _ hg))

open private inv_eq_self_of_biInvariantHaar from
  Langlands.Representation.RealReductive.UnitaryCentralizerExponentialDescent

private theorem integral_unitaryLieCompactConjugationAverage
    [LocallyCompactSpace G] [SecondCountableTopology G]
    {μ : Measure G} [IsHaarMeasure μ] {z : G} (hZ : IsClosed (Z z : Set G))
    (η : Measure (Z z)) [η.IsHaarMeasure] [η.IsMulRightInvariant] (hη : η.Regular)
    {F : A → ℂ} (hF : Continuous F) (hS : HasCompactSupport F)
    {θ : Angles} (hθ : θ ∈ unitaryLieRegularAngles) (b : C_c(G, ℝ))
    (hb : ∀ g : G, F (Ad g (torusAngleMap ι n θ)) ≠ 0 →
      (∫ h : Z z, b (h.val * g) ∂η) = 1) :
    (∫ h : Z z, unitaryLieCompactConjugationAverage μ b F
      (Ad h.val (torusAngleMap ι n θ)) ∂η) = unitaryLieTorusOrbitGroupIntegral μ F θ := by
  let X := torusAngleMap ι n θ
  let φ (g : G) := F (Ad g X)
  let : LocallyCompactSpace (Z z) := hZ.locallyCompactSpace
  let : SecondCountableTopology (Z z) := TopologicalSpace.Subtype.secondCountableTopology _
  let : η.Regular := hη
  have hφ : Continuous φ := hF.comp (continuous_unitaryLieMatrixConjugation.clm_apply continuous_const)
  have hK : IsCompact (tsupport φ) := hasCompactSupport_orbitalIntegrand hS hθ
  let B (h : Z z) (g : G) := b (h.val * g) • φ g
  have hB : Integrable (uncurry B) (η.prod μ) := by
    have hcont : Continuous (uncurry B) :=
      (b.continuous.comp ((continuous_subtype_val.comp continuous_fst).mul continuous_snd)).smul
        (hφ.comp continuous_snd)
    apply hcont.integrable_of_hasCompactSupport
    have hC : IsCompact ((Subtype.val : Z z → G) ⁻¹' (tsupport b * (tsupport φ)⁻¹)) :=
      hZ.isClosedEmbedding_subtypeVal.isCompact_preimage (b.hasCompactSupport.mul hK.inv)
    apply HasCompactSupport.of_support_subset_isCompact (hC.prod hK)
    intro q hq
    have hbq : b (q.1.val * q.2) ≠ 0 := fun h => hq (by simp [uncurry, B, h])
    have hφq : φ q.2 ≠ 0 := fun h => hq (by simp [uncurry, B, h])
    have hqK := subset_tsupport _ hφq
    exact ⟨⟨q.1.val * q.2, subset_tsupport b hbq, q.2⁻¹, by simpa using hqK, by simp⟩, hqK⟩
  let : IsInvInvariant η := ⟨inv_eq_self_of_biInvariantHaar η⟩
  change (∫ h : Z z, unitaryLieCompactConjugationAverage μ b F (Ad h.val X) ∂η) =
    ∫ g, φ g ∂μ
  calc
    _ = ∫ h : Z z, unitaryLieCompactConjugationAverage μ b F (Ad h.val⁻¹ X) ∂η := by
      symm
      exact integral_inv_eq_self (fun h : Z z =>
        unitaryLieCompactConjugationAverage μ b F (Ad h.val X)) η
    _ = ∫ h : Z z, ∫ g : G, B h g ∂μ ∂η := by
      apply integral_congr_ae (Eventually.of_forall fun h => ?_)
      unfold unitaryLieCompactConjugationAverage
      rw [← integral_mul_left_eq_self (fun g : G => b g • F (Ad g (Ad h.val⁻¹ X))) h.val]
      simp only [B, φ, unitaryLieConjugation_comp_apply, inv_mul_cancel_left]
    _ = ∫ g : G, ∫ h : Z z, B h g ∂η ∂μ := integral_integral_swap hB
    _ = _ := by
      apply integral_congr_ae (Eventually.of_forall fun g => ?_)
      change (∫ h : Z z, b (h.val * g) • φ g ∂η) = φ g
      rw [integral_smul_const]
      by_cases hg : φ g = 0
      · rw [hg, smul_zero]
      · rw [hb g hg, one_smul]

theorem exists_unitaryLieCompactConjugators_near_angle (θ₀ : Angles)
    {L : Set A} (hL : IsCompact L) :
    ∃ K : Set (LeftQuotient (Z (torusPoint ι n p θ₀))), IsCompact K ∧
      ∀ᶠ θ in 𝓝 θ₀, ∀ g : G, Ad g (torusAngleMap ι n θ) ∈ L → leftQuotientMap _ g ∈ K := by
  let d (θ : Angles) (i : ι) (k : Fin n) := circlePoint (θ (i, k))
  have hd : Continuous d := continuous_pi fun i => continuous_pi fun k =>
    contDiff_circlePoint.continuous.comp (continuous_apply (i, k))
  have hdiag (θ : Angles) (i : ι) :
      unitaryMatrices ι n p (torusPoint ι n p θ) i = diagonal (d θ i) := rfl
  obtain ⟨r, hr, hsep⟩ := exists_closedBall_separated_unitaryAngles θ₀
  let T := d '' Metric.closedBall θ₀ r
  have hT : IsCompact T := (isCompact_closedBall _ _).image hd
  have hTsep : ∀ a ∈ T, ∀ i k l, d θ₀ i k ≠ d θ₀ i l → a i k ≠ a i l := by
    rintro _ ⟨θ, hθ, rfl⟩
    exact hsep θ hθ
  let C := (unitaryMatrices ι n p) ⁻¹' ((NormedSpace.exp : A → A) '' L)
  have hC : IsCompact C := isClosedEmbedding_unitaryMatrices.isCompact_preimage
    (hL.image NormedSpace.exp_continuous)
  obtain ⟨K, hK, hconj⟩ := exists_compact_unitary_cluster_conjugators (hdiag θ₀) hT hTsep hC
  refine ⟨K, hK, ?_⟩
  filter_upwards [Metric.closedBall_mem_nhds θ₀ hr] with θ hθ g hg
  apply hconj _ (mem_image_of_mem d hθ) _ (hdiag θ) g
  refine ⟨Ad g (torusAngleMap ι n θ), hg, ?_⟩
  change NormedSpace.exp (↑g.val⁻¹ * torusAngleMap ι n θ * ↑g.val : A) =
    ↑((g⁻¹ * torusPoint ι n p θ * g).val)
  calc
    _ = ↑g.val⁻¹ * NormedSpace.exp (torusAngleMap ι n θ) * ↑g.val :=
      NormedSpace.exp_units_conj' g.val _
    _ = _ := by rw [exp_torusAngleMap]; rfl

private theorem unitaryLieMatrixConjugation_torusAngleMap_fixed {θ₀ : Angles}
    (hθ₀ : ∀ i k l, circlePoint (θ₀ (i, k)) = circlePoint (θ₀ (i, l)) →
      θ₀ (i, k) = θ₀ (i, l))
    (h : Z (torusPoint ι n p θ₀)) :
    Ad h.val (torusAngleMap ι n θ₀) = torusAngleMap ι n θ₀ := by
  let z := torusPoint ι n p θ₀
  have hcomm : Commute h.val z :=
    Subgroup.mem_centralizer_singleton_iff.mp
      (by simpa only [twistedCentralizer_id] using h.2)
  have hmul : Commute (unitaryMatricesHom h.val) (torusAngleMap ι n θ₀) := by
    have H := hcomm.map (unitaryMatricesHom : G →* A)
    change (unitaryMatricesHom h.val * unitaryMatricesHom z : A) = _ at H
    change (unitaryMatricesHom h.val * torusAngleMap ι n θ₀ : A) = _
    funext i
    have he := congrFun H i
    change unitaryMatricesHom h.val i * diagonal (fun k => circlePoint (θ₀ (i, k))) =
      diagonal (fun k => circlePoint (θ₀ (i, k))) * unitaryMatricesHom h.val i at he
    apply mul_diagonal_eq_diagonal_mul_iff.mpr
    intro k l hkl
    apply mul_diagonal_eq_diagonal_mul_iff.mp he k l
    exact fun heq => hkl (by rw [hθ₀ i k l heq])
  change unitaryMatricesHom h.val⁻¹ * torusAngleMap ι n θ₀ * unitaryMatricesHom h.val = _
  rw [mul_assoc, ← hmul.eq, ← mul_assoc, ← map_mul, inv_mul_cancel, map_one, one_mul]

/-- A compactly supported smooth matrix test descends to one test on
the Lie algebra of the reference centralizer, for nearby regular angles.
The displayed condition on circular eigenvalues ensures the centralizer
fixes the reference imaginary diagonal. -/
theorem exists_unitaryLieCentralizerDescent (μ : Measure G) [μ.IsHaarMeasure]
    {θ₀ : Angles}
    (hθ₀ : ∀ i k l, circlePoint (θ₀ (i, k)) = circlePoint (θ₀ (i, l)) →
      θ₀ (i, k) = θ₀ (i, l))
    (η : Measure (Z (torusPoint ι n p θ₀))) [η.IsHaarMeasure] [η.IsMulRightInvariant]
    {F : A → ℂ} (hF : ContDiff ℝ ∞ F) (hS : HasCompactSupport F) :
    ∃ W : A → ℂ, ContDiff ℝ ∞ W ∧ HasCompactSupport W ∧
      ∀ᶠ x in 𝓝 (0 : Angles), θ₀ + x ∈ unitaryLieRegularAngles →
        unitaryCentralizerLieAngleIntegral (torusPoint ι n p θ₀) η W x =
          unitaryLieTorusOrbitGroupIntegral μ F (θ₀ + x) := by
  let z := torusPoint ι n p θ₀
  let X := torusAngleMap ι n θ₀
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
  let K₀ := Classical.choice (inferInstance : Nonempty (TopologicalSpace.PositiveCompacts (Z z)))
  let : η.Regular :=
    regular_of_isMulLeftInvariant K₀.isCompact K₀.interior_nonempty K₀.isCompact.measure_lt_top.ne
  obtain ⟨K, hK, hnear⟩ := exists_unitaryLieCompactConjugators_near_angle (p := p) θ₀ hS
  obtain ⟨b, _, hb⟩ := realQuotientCompactNormalization (Z z) hZ η K hK
  let V := unitaryLieCompactConjugationAverage μ b F
  let W (Y : A) := V (X + Y)
  have hV := contDiff_unitaryLieCompactConjugationAverage (μ := μ) b hF
  have hVS := hasCompactSupport_unitaryLieCompactConjugationAverage μ b hS
  refine ⟨W, hV.comp (contDiff_const.add contDiff_id),
    hVS.comp_isClosedEmbedding (Homeomorph.addLeft X).isClosedEmbedding, ?_⟩
  have ht : Tendsto (fun x : Angles => θ₀ + x) (𝓝 0) (𝓝 θ₀) := by
    have ht' := ((continuous_const (y := θ₀)).add continuous_id).tendsto (0 : Angles)
    change Tendsto (fun x : Angles => θ₀ + x) (𝓝 0) (𝓝 (θ₀ + 0)) at ht'
    rwa [add_zero] at ht'
  filter_upwards [ht.eventually hnear] with x hx hreg
  have hshift :
      unitaryCentralizerLieAngleIntegral z η W x =
        ∫ h : Z z, V (Ad h.val (torusAngleMap ι n (θ₀ + x))) ∂η := by
    apply integral_congr_ae (Eventually.of_forall fun h => ?_)
    change V (X + Ad h.val (torusAngleMap ι n x)) = _
    rw [map_add, map_add, unitaryLieMatrixConjugation_torusAngleMap_fixed hθ₀ h]
  rw [hshift]
  apply integral_unitaryLieCompactConjugationAverage hZ η (inferInstance : η.Regular)
    hF.continuous hS hreg b
  intro g hg
  exact hb g (hx g (subset_tsupport _ hg))

/-- The local matrix test may be restricted to the eigenvalue blocks,
with any bi-invariant Haar measure on the block group. -/
theorem exists_unitaryBlockLieCentralizerDescent (μ : Measure G) [μ.IsHaarMeasure]
    {θ₀ : Angles}
    (hθ₀ : ∀ i k l, circlePoint (θ₀ (i, k)) = circlePoint (θ₀ (i, l)) →
      θ₀ (i, k) = θ₀ (i, l))
    {F : A → ℂ} (hF : ContDiff ℝ ∞ F) (hS : HasCompactSupport F) :
    let d (i : ι) (k : Fin n) : ℂ := circlePoint (θ₀ (i, k))
    ∀ (η : Measure (unitaryProductBlockAdjoint d p).unitary)
      [η.IsHaarMeasure] [η.IsMulRightInvariant],
    ∃ W : UnitaryProductBlockMatrices d → ℂ, ContDiff ℝ ∞ W ∧ HasCompactSupport W ∧
      ∀ᶠ x in 𝓝 (0 : Angles), θ₀ + x ∈ unitaryLieRegularAngles →
        unitaryBlockLieOrbitalIntegral d η W (unitaryBlockAngleEquiv d x) =
          unitaryLieTorusOrbitGroupIntegral μ F (θ₀ + x) := by
  intro d η _ _
  let z := torusPoint ι n p θ₀
  have hdiag (i : ι) : unitaryMatrices ι n p z i = diagonal (d i) := rfl
  let e := unitaryProductBlockCentralizerEquiv hdiag
  let ρ := η.map e
  let : ρ.IsHaarMeasure := e.isHaarMeasure_map η
  let : ρ.IsMulRightInvariant := isMulRightInvariant_map e η
  have hρ : ρ.map e.symm = η := e.toHomeomorph.toMeasurableEquiv.map_symm_map
  obtain ⟨V, hV, hVS, hnear⟩ := exists_unitaryLieCentralizerDescent μ hθ₀ ρ hF hS
  obtain ⟨hW, hWS, _⟩ := unitaryProductBlockTest d hV hVS
  refine ⟨V ∘ unitaryProductBlockEmbedding d, hW, hWS, ?_⟩
  filter_upwards [hnear] with x hx hreg
  have he := unitaryCentralizerLieAngleIntegral_eq_blockLieOrbitalIntegral d hdiag ρ V x
  change _ = unitaryBlockLieOrbitalIntegral d (ρ.map e.symm)
    (V ∘ unitaryProductBlockEmbedding d) (unitaryBlockAngleEquiv d x) at he
  rw [hρ] at he
  exact he.symm.trans (hx hreg)

end

end Langlands.RealReductive
