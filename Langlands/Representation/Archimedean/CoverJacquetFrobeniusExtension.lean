import Langlands.Representation.Archimedean.CoverJacquetFrobeniusGlobal
import Langlands.Representation.Archimedean.CoverJacquetFrobeniusIntegrated
import Langlands.Representation.Archimedean.CoverInductionCompactPairing
import Langlands.Representation.Archimedean.CoverInductionInStagesEquivariance
import Langlands.Representation.Archimedean.CoverMinimalSchwartzPreimagesChamber

/-! # Hilbert extension of the compact Frobenius adjoint -/

set_option autoImplicit false
set_option synthInstance.maxHeartbeats 150000

noncomputable section

open Function Langlands.Archimedean Langlands.LinearLieGroup MeasureTheory Set
open scoped ComplexConjugate InnerProductSpace

namespace Langlands.RealReductive.RealReductiveGroup.CoverJacquetEigenquotient

attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace

private theorem inner_toLp_eq {K W : Type*} [TopologicalSpace K] [CompactSpace K]
    [MeasurableSpace K] [BorelSpace K] [NormedAddCommGroup W] [InnerProductSpace ℂ W]
    [SecondCountableTopologyEither K W]
    (ν : Measure K) [IsFiniteMeasure ν] (x y : C(K, W)) :
    ⟪ContinuousMap.toLp 2 ν ℂ x, ContinuousMap.toLp 2 ν ℂ y⟫_ℂ =
      ∫ k, ⟪x k, y k⟫_ℂ ∂ν := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) ν x,
    ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) ν y] with k hx hy
  rw [hx, hy]

variable {𝔸 : Type*} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
  {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G}
  {E : Type*} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
  {p : E →* G} {hp : IsFiniteCentralCover p}
  {π : IrreducibleUnitaryHilbertRepresentation E (R.coverMaximalCompact p)}
  {P : ParabolicPair R} (d : CoverJacquetEigenquotient R p hp π P)
  [MeasurableSpace E] [BorelSpace E]
  (ν : Measure (R.coverMaximalCompact p)) [ν.IsHaarMeasure] [IsProbabilityMeasure ν]
  (μ : Measure E) [μ.IsHaarMeasure] (hP : IsMinimalParabolicPair P)

local notation "K" => R.coverMaximalCompact p
local notation "V" => (R.coverCompactFinitePart p hp π : Type _)
local notation "τ" => d.inducing.action
local notation "W" => d.inducing.Space
local notation "Wc" => InducedFamilyCompactPicture p P τ
local notation "Wf" => (inducedFamilyKFinite p P τ : Type _)
local notation "j" => R.coverCompactFiniteInclusion p hp π
local notation "λ₀" => d.normalizedExponent
local notation "η" => P.hermitianDualExponent λ₀
local notation "J" => d.frobeniusSectionAt ν μ hP λ₀

omit [MeasurableSpace E] [BorelSpace E] in
private theorem continuous_inducedValue {ξ : P.ComplexDual} (F : P.inducedSmooth p τ ξ) :
    Continuous F.val := by
  obtain ⟨D, hD, hc, _⟩ := F.property.1
  rw [← hD]
  exact hc []

set_option maxHeartbeats 900000 in
/-- The integrated Hilbert coefficient is the compact pairing with the integrated
induced section, tested against an arbitrary group translate of a Frobenius section. -/
theorem inner_coverSchwartzHilbertIntegral_frobenius [SecondCountableTopology E]
    (hR : R.IsInnerType) (w : Wf) (F : P.inducedSmooth p τ η)
    (hw : RealizesInducedFamilyVector p P τ F w.val)
    (f : CoverSchwartzSpace R p μ) (u : Wc)
    (hu : IsIntegratedInducedFamilyAction p P τ μ f F u) (g : E) (v : V) :
    ⟪π.action g (j v), coverSchwartzHilbertIntegral π μ (j (d.frobeniusAdjoint ν μ hP w)) f⟫_ℂ =
      ∫ k : K, ⟪(J v).val (g⁻¹ * (k : E)), u k⟫_ℂ ∂ν := by
  let : CompactSpace K := isCompact_iff_compactSpace.mp (R.isCompact_coverMaximalCompact p hp)
  let : SecondCountableTopology K := Topology.IsInducing.subtypeVal.secondCountableTopology
  let w₀ := P.inducedSmoothTranslateCompact p F 1
  let Fg := P.inducedSmoothTranslateCompact p (J v) g
  let B := ContinuousMap.toLp (E := W) 2 ν ℂ
  let T : E →* (C(K, W) →L[ℂ] C(K, W)) := P.coverMinimalCompactAction p hp hP η
  let wH := j (d.frobeniusAdjoint ν μ hP w)
  have hw₀ (k : K) : F.val k = w₀ k := by
    change F.val (k : E) = F.val ((1 : E)⁻¹ * (k : E))
    rw [inv_one, one_mul]
  have hT (a : E) (k : K) : T a w₀ k = F.val (a⁻¹ * (k : E)) :=
    P.coverMinimalCompactAction_apply_induced p hp hP η τ F w₀ hw₀ a k
  have hw' (k : K) : F.val k = w.val k := congrFun hw k
  have hCoeff (a : E) : ⟪π.action g (j v), π.action a wH⟫_ℂ =
      ⟪B Fg, B (T a w₀)⟫_ℂ := by
    have hg : π.action g (j v) = π.action a (π.action (a⁻¹ * g) (j v)) := by
      rw [← mul_apply_eq_comp, ← map_mul, mul_inv_cancel_left]
    rw [hg, π.unitary, inner_toLp_eq]
    have h := d.integral_inner_frobeniusSectionAt_translate ν μ hP hR w (a⁻¹ * g) v
    have hConj := congrArg (starRingEnd ℂ) h
    rw [inner_conj_symm] at hConj
    rw [← hConj]
    let F' := P.inducedSectionLeftTranslate p τ λ₀ (a⁻¹ * g) (J v)
    have hPair := P.coverCompactHermitianPairing_translate p hp ν hR τ d.inducing_unitary
      λ₀ F' F (d.continuous_inducedValue F') (d.continuous_inducedValue F) a⁻¹
    unfold frobeniusTranslatedPairing
    rw [← integral_conj]
    simp only [inner_conj_symm, ← hw']
    change ParabolicPair.coverCompactHermitianPairing p ν F'.val F.val = _
    rw [← hPair]
    unfold ParabolicPair.coverCompactHermitianPairing
    apply integral_congr_ae
    filter_upwards [] with k
    rw [hT]
    change ⟪(J v).val ((a⁻¹ * g)⁻¹ * (a⁻¹ * (k : E))), F.val (a⁻¹ * (k : E))⟫_ℂ =
      ⟪(J v).val (g⁻¹ * (k : E)), F.val (a⁻¹ * (k : E))⟫_ℂ
    simp only [mul_inv_rev, inv_inv, mul_assoc, mul_inv_cancel_left]
  rw [coverSchwartzHilbertIntegral_apply, ← integral_inner
    (integrable_coverSchwartzHilbertOrbit π μ wH f)]
  simp_rw [inner_smul_right, hCoeff]
  let L : C(K, W) →L[ℂ] ℂ := (innerSL ℂ (B Fg)).comp B
  have hi := P.integrable_coverMinimalSchwartzAction p hp hP μ η w₀ f
  have he (a : E) : f.val a * ⟪B Fg, B (T a w₀)⟫_ℂ = L (f.val a • T a w₀) := by
    rw [map_smul]
    rfl
  simp_rw [he]
  rw [L.integral_comp_comm hi]
  let u₀ := P.coverMinimalSchwartzIntegratedAction p hp hP μ η w₀ f
  change ⟪B Fg, B u₀⟫_ℂ = _
  rw [inner_toLp_eq]
  apply integral_congr_ae
  filter_upwards [] with k
  have h := (P.coverMinimalSchwartzIntegratedAction_apply_induced p hp hP μ η τ F w₀ hw₀ f k).2
  change u₀ k = _ at h
  rw [h, (hu k).2]
  rfl

omit [MeasurableSpace E] [BorelSpace E] in
private theorem inducing_admissibleUnitary :
    IsAdmissibleUnitaryInducingData p P τ := by
  let : FiniteDimensional ℂ W := d.inducing_finiteDimensional
  refine ⟨d.inducing.continuous_action, d.inducing_irreducible, ?_, ?_⟩
  · intro n r hr
    infer_instance
  · intro m u
    rw [norm_eq_sqrt_re_inner (𝕜 := ℂ), d.inducing_unitary,
      ← norm_eq_sqrt_re_inner (𝕜 := ℂ)]

set_option maxHeartbeats 650000 in
private theorem exists_frobeniusHilbertLift [SecondCountableTopology E] (hR : R.IsInnerType) :
    ∃ A : Wc →L[ℂ] π.Space, ∀ (u : Wc) (g : E) (v : V),
      ⟪π.action g (j v), A u⟫_ℂ = ∫ k : K, ⟪(J v).val (g⁻¹ * (k : E)), u k⟫_ℂ ∂ν := by
  borelize E
  obtain ⟨w, U, L, _, hU, _, _, hL⟩ :=
    hasHolomorphicSchwartzPreimages_of_minimal p P τ hp hP d.inducing_admissibleUnitary
      μ inferInstance {η} isCompact_singleton
  obtain ⟨F, hw, hF⟩ := hL η (hU (mem_singleton η))
  refine ⟨(coverSchwartzHilbertIntegral π μ (j (d.frobeniusAdjoint ν μ hP w))).comp (L η),
    fun u g v => ?_⟩
  exact d.inner_coverSchwartzHilbertIntegral_frobenius ν μ hP hR w F hw (L η u) u (hF u) g v

variable [SecondCountableTopology E] (hR : R.IsInnerType)

/-- The compact Frobenius adjoint extended from compact-finite sections to
the smooth compact picture, with values in the unitary Hilbert space. -/
def frobeniusHilbertLift : Wc →L[ℂ] π.Space :=
  (d.exists_frobeniusHilbertLift ν μ hP hR).choose

/-- All translated compact-finite Hilbert tests of the extension are given by
the compact pairing with the corresponding translated Frobenius section. -/
theorem inner_frobeniusHilbertLift_translate (u : Wc) (g : E) (v : V) :
    ⟪π.action g (j v), d.frobeniusHilbertLift ν μ hP hR u⟫_ℂ =
      ∫ k : K, ⟪(J v).val (g⁻¹ * (k : E)), u k⟫_ℂ ∂ν :=
  (d.exists_frobeniusHilbertLift ν μ hP hR).choose_spec u g v

/-- On compact-finite vectors the continuous extension is the original adjoint. -/
theorem frobeniusHilbertLift_compactFinite (w : Wf) :
    d.frobeniusHilbertLift ν μ hP hR w.val = j (d.frobeniusAdjoint ν μ hP w) := by
  apply (R.denseRange_coverCompactFiniteInclusion p hp π ν μ).eq_of_inner_right ℂ
  intro v
  have h := d.inner_frobeniusHilbertLift_translate ν μ hP hR w.val 1 v
  have h' := d.integral_inner_frobeniusSectionAt_translate ν μ hP hR w 1 v
  have h'' := congrArg (starRingEnd ℂ) h'
  rw [inner_conj_symm] at h''
  simp only [map_one, one_apply_eq_self] at h h''
  rw [h, ← h'']
  unfold frobeniusTranslatedPairing
  rw [← integral_conj]
  simp only [inner_conj_symm]

/-- The extension has dense Hilbert image since its compact-finite adjoint
already maps onto the compact-finite vectors. -/
theorem denseRange_frobeniusHilbertLift : DenseRange (d.frobeniusHilbertLift ν μ hP hR) := by
  intro y
  apply closure_mono _ (R.denseRange_coverCompactFiniteInclusion p hp π ν μ y)
  rintro _ ⟨v, rfl⟩
  obtain ⟨w, rfl⟩ := d.frobeniusAdjoint_surjective ν μ hP v
  exact ⟨w.val, d.frobeniusHilbertLift_compactFinite ν μ hP hR w⟩

set_option maxHeartbeats 650000 in
/-- The extension intertwines the group actions when its compact arguments
are the restrictions of a section and its left translate. -/
theorem frobeniusHilbertLift_translate (F : P.inducedSmooth p τ η) (a : E) (u u' : Wc)
    (hu : RealizesInducedFamilyVector p P τ F u)
    (hu' : RealizesInducedFamilyVector p P τ (P.inducedSectionLeftTranslate p τ η a F) u') :
    d.frobeniusHilbertLift ν μ hP hR u' = π.action a (d.frobeniusHilbertLift ν μ hP hR u) := by
  apply (R.denseRange_coverCompactFiniteInclusion p hp π ν μ).eq_of_inner_right ℂ
  intro v
  let A := d.frobeniusHilbertLift ν μ hP hR
  change ⟪j v, A u'⟫_ℂ = ⟪j v, π.action a (A u)⟫_ℂ
  have hu₀ (k : K) : u k = F.val k := (congrFun hu k).symm
  have hu₁ (k : K) : u' k = F.val (a⁻¹ * (k : E)) := (congrFun hu' k).symm
  have hv : j v = π.action a (π.action a⁻¹ (j v)) := by
    rw [← mul_apply_eq_comp, ← map_mul, mul_inv_cancel, map_one, one_apply_eq_self]
  calc
    ⟪j v, A u'⟫_ℂ =
        ∫ k : K, ⟪(J v).val k, F.val (a⁻¹ * (k : E))⟫_ℂ ∂ν := by
      simpa only [map_one, one_apply_eq_self, inv_one, one_mul, hu₁] using
        d.inner_frobeniusHilbertLift_translate ν μ hP hR u' 1 v
    _ = ∫ k : K, ⟪(J v).val (a * (k : E)), F.val k⟫_ℂ ∂ν := by
      let F' := P.inducedSectionLeftTranslate p τ λ₀ a⁻¹ (J v)
      have h := P.coverCompactHermitianPairing_translate p hp ν hR τ d.inducing_unitary
        λ₀ F' F (d.continuous_inducedValue F') (d.continuous_inducedValue F) a⁻¹
      unfold ParabolicPair.coverCompactHermitianPairing at h
      change (∫ k : K, ⟪(J v).val (a⁻¹⁻¹ * (a⁻¹ * (k : E))),
        F.val (a⁻¹ * (k : E))⟫_ℂ ∂ν) =
        ∫ k : K, ⟪(J v).val (a⁻¹⁻¹ * (k : E)), F.val k⟫_ℂ ∂ν at h
      simpa only [inv_inv, mul_inv_cancel_left] using h
    _ = ⟪π.action a⁻¹ (j v), A u⟫_ℂ := by
      simpa only [inv_inv, hu₀] using
        (d.inner_frobeniusHilbertLift_translate ν μ hP hR u a⁻¹ v).symm
    _ = ⟪j v, π.action a (A u)⟫_ℂ := by
      rw [← π.unitary a _ (A u), ← hv]

end Langlands.RealReductive.RealReductiveGroup.CoverJacquetEigenquotient
