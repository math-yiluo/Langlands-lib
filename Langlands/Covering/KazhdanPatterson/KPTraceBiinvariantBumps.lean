import Langlands.Covering.KazhdanPatterson.KPTraceConcentratedSquarePowers
import Langlands.Covering.KazhdanPatterson.KPFixedCentreRadialNeighborhood
import Langlands.Covering.KazhdanPatterson.KPArchAbelPowers

/-! # Bi-invariant radial bumps at the infinite places

Smooth, real, nonnegative test functions on `GL_n(K_v)` at an infinite place `v`, invariant
on both sides under the local maximal compact `kpInfiniteCompactAt n v` and supported in any
given open neighbourhood of it. Their square powers detect a source spherical at infinity
(`exists_kpRadialBumpSquarePowers`). -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 8192
set_option quotPrecheck false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
namespace Langlands.KazhdanPatterson
open _root_.MeasureTheory _root_.MeasureTheory.Measure Global Automorphic
open Langlands.TraceFormula ArchimedeanGL ArchimedeanUnitary KPArchRadial
open NumberField.InfinitePlace NumberField.InfinitePlace.Completion
open scoped Classical CompactlySupported ComplexConjugate Matrix.Norms.Operator ContDiff Manifold

variable {K : Type} [Field K] [NumberField K]
local notation "I" => NumberField.InfinitePlace K

section Complexify
variable (n : ℕ) (v : NumberField.InfinitePlace K)

/-- The local general linear group at an infinite place, embedded in `GL_n(ℂ)` by the
completion embedding `extensionEmbedding v`. -/
def kpInfiniteComplexify : GeneralLinear n v.Completion →* GL (Fin n) ℂ :=
  Units.map (extensionEmbedding v).mapMatrix.toMonoidHom

omit [NumberField K] in
theorem kpInfiniteComplexify_val (g : GeneralLinear n v.Completion) :
    (kpInfiniteComplexify n v g).val = g.val.map (extensionEmbedding v) := rfl

omit [NumberField K] in
theorem isClosedEmbedding_kpInfiniteComplexify :
    Topology.IsClosedEmbedding (kpInfiniteComplexify n v) := by
  have h : Topology.IsClosedEmbedding
      (fun M : Matrix (Fin n) (Fin n) v.Completion => M.map (extensionEmbedding v)) :=
    (isometry_extensionEmbedding v).isClosedEmbedding.matrix_map
  have h' : Topology.IsClosedEmbedding ⇑((extensionEmbedding v).mapMatrix.toMonoidHom) := h
  exact h'.units_map

end Complexify

section Membership

omit [NumberField K] in
private theorem mixed_real(a : NumberField.InfiniteAdeleRing K) (w : I) (hw : w.IsReal) :
    (NumberField.InfiniteAdeleRing.ringEquiv_mixedSpace K a).1 ⟨w, hw⟩ = extensionEmbeddingOfIsReal hw (a w) := by
  have h := infiniteAdeleCoordinates_symm_real K (NumberField.InfiniteAdeleRing.ringEquiv_mixedSpace K a) w hw
  rw [RingEquiv.symm_apply_apply] at h
  rw [h, ← ringEquivRealOfIsReal_apply, RingEquiv.apply_symm_apply]

omit [NumberField K] in
private theorem mixed_complex(a : NumberField.InfiniteAdeleRing K) (w : I) (hw : w.IsComplex) :
    (NumberField.InfiniteAdeleRing.ringEquiv_mixedSpace K a).2 ⟨w, hw⟩ = extensionEmbedding w (a w) := by
  have h := infiniteAdeleCoordinates_symm_complex K (NumberField.InfiniteAdeleRing.ringEquiv_mixedSpace K a) w hw
  rw [RingEquiv.symm_apply_apply] at h
  rw [h, ← ringEquivComplexOfIsComplex_apply hw, RingEquiv.apply_symm_apply]

private theorem real_unitary_iff {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    A ∈ Matrix.unitaryGroup (Fin n) ℝ ↔
      A.map Complex.ofRealHom ∈ Matrix.unitaryGroup (Fin n) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.mem_unitaryGroup_iff]
  have hs : star (A.map Complex.ofRealHom) = (star A).map Complex.ofRealHom := by
    rw [Matrix.star_eq_conjTranspose, Matrix.star_eq_conjTranspose]
    exact (Matrix.conjTranspose_map _ fun x => (Complex.conj_ofReal x).symm).symm
  rw [hs, ← Matrix.map_mul]
  constructor
  · intro h
    rw [h]
    exact Matrix.map_one _ (map_zero _) (map_one _)
  · intro h
    exact Matrix.map_injective (f := ⇑Complex.ofRealHom) Complex.ofReal_injective
      (h.trans (Matrix.map_one _ (map_zero _) (map_one _)).symm)

private theorem symm_mulSingle_entry {n : ℕ} (v : I) (g : GeneralLinear n v.Completion)
    (i j : Fin n) (w : I) :
    ((infiniteAdelicGLCoordinates K n).symm (Pi.mulSingle v g)).val i j w =
      ((Pi.mulSingle v g : ∀ w : I, GeneralLinear n w.Completion) w).val i j := rfl

/-- The local maximal compact at `v` is the inverse image of the unitary group under the
complexification at `v`. -/
theorem mem_kpInfiniteCompactAt_iff {n : ℕ} (v : I) (g : GeneralLinear n v.Completion) :
    g ∈ kpInfiniteCompactAt n v ↔
      (kpInfiniteComplexify n v g).val ∈ Matrix.unitaryGroup (Fin n) ℂ := by
  let x := (infiniteAdelicGLCoordinates K n).symm (Pi.mulSingle v g)
  have hreal (w : {w : I // w.IsReal}) : ArchimedeanGL.realMatrix K n
      (archimedeanGLCoordinates K n x) w =
        if h : w.val = v then (h ▸ g : GeneralLinear n w.val.Completion).val.map
          (extensionEmbeddingOfIsReal w.property) else 1 := by
    ext i j
    change (NumberField.InfiniteAdeleRing.ringEquiv_mixedSpace K (x.val i j)).1 w = _
    rw [mixed_real _ w.val w.property, symm_mulSingle_entry]
    obtain ⟨w, hw⟩ := w
    by_cases h : w = v
    · subst h
      simp
    · simp only [dite_eq_right h, Pi.mulSingle_eq_of_ne h]
      rw [Units.val_one, Matrix.one_apply, Matrix.one_apply]
      split_ifs <;> simp
  have hcomplex (w : {w : I // w.IsComplex}) : ArchimedeanGL.complexMatrix K n
      (archimedeanGLCoordinates K n x) w =
        if h : w.val = v then (h ▸ g : GeneralLinear n w.val.Completion).val.map
          (extensionEmbedding w.val) else 1 := by
    ext i j
    change (NumberField.InfiniteAdeleRing.ringEquiv_mixedSpace K (x.val i j)).2 w = _
    rw [mixed_complex _ w.val w.property, symm_mulSingle_entry]
    obtain ⟨w, hw⟩ := w
    by_cases h : w = v
    · subst h
      simp
    · simp only [dite_eq_right h, Pi.mulSingle_eq_of_ne h]
      rw [Units.val_one, Matrix.one_apply, Matrix.one_apply]
      split_ifs <;> simp
  change x ∈ standardInfiniteCompact K n ↔ _
  rw [mem_standardInfiniteCompact_iff, kpInfiniteComplexify_val]
  rcases isReal_or_isComplex v with hv | hv
  · have hmap : g.val.map (extensionEmbedding v) =
        (g.val.map (extensionEmbeddingOfIsReal hv)).map Complex.ofRealHom := by
      ext i j
      simp [extensionEmbeddingOfIsReal_apply]
    rw [hmap, ← real_unitary_iff]
    constructor
    · rintro ⟨hr, -⟩
      simpa [hreal] using hr ⟨v, hv⟩
    · intro h
      refine ⟨fun w => ?_, fun w => ?_⟩
      · rw [hreal]
        by_cases hw : w.val = v
        · obtain ⟨w, hw'⟩ := w
          subst hw
          simpa using h
        · rw [dite_eq_right hw]
          exact one_mem _
      · rw [hcomplex, dite_eq_right]
        · exact one_mem _
        · intro hw
          exact not_isReal_iff_isComplex.mpr w.property (hw ▸ hv)
  · constructor
    · rintro ⟨-, hc⟩
      simpa [hcomplex] using hc ⟨v, hv⟩
    · intro h
      refine ⟨fun w => ?_, fun w => ?_⟩
      · rw [hreal, dite_eq_right]
        · exact one_mem _
        · intro hw
          exact not_isReal_iff_isComplex.mpr hv (hw ▸ w.property)
      · rw [hcomplex]
        by_cases hw : w.val = v
        · obtain ⟨w, hw'⟩ := w
          subst hw
          simpa using h
        · rw [dite_eq_right hw]
          exact one_mem _

end Membership

section Bump
variable (n : ℕ) (v : NumberField.InfinitePlace K)

/-- The radial bump at an infinite place: the smooth cutoff `radialCutoff 1 C` of the height
`‖T‖² + ‖T⁻¹‖²` (squared Hilbert–Schmidt norms) of the complexified matrix. -/
def kpInfiniteRadialBump (C : ℝ) : C_c(GeneralLinear n v.Completion, ℂ) where
  toFun g := radialCutoff 1 C (kpInfiniteComplexify n v g).val
  continuous_toFun := (contDiff_radialCutoff n one_pos C).continuous.comp
    (Units.continuous_val.comp (isClosedEmbedding_kpInfiniteComplexify n v).continuous)
  hasCompactSupport' :=
    (hasCompactSupport_radialCutoff_group n one_pos C).comp_isClosedEmbedding
      (isClosedEmbedding_kpInfiniteComplexify n v)

omit [NumberField K] in
theorem kpInfiniteRadialBump_apply (C : ℝ) (g : GeneralLinear n v.Completion) :
    kpInfiniteRadialBump n v C g = radialCutoff 1 C (kpInfiniteComplexify n v g).val := rfl

omit [NumberField K] in
theorem kpInfiniteRadialBump_nonneg (C : ℝ) (g : GeneralLinear n v.Completion) :
    0 ≤ (kpInfiniteRadialBump n v C g).re ∧ (kpInfiniteRadialBump n v C g).im = 0 :=
  radialCutoff_nonneg 1 C (Units.isUnit _)

omit [NumberField K] in
theorem kpInfiniteRadialBump_one_pos {C : ℝ} (hC : 2 * (n : ℝ) < C) :
    0 < (kpInfiniteRadialBump n v C 1).re := by
  rw [kpInfiniteRadialBump_apply, map_one, Units.val_one]
  exact radialCutoff_pos 1 isUnit_one ((radialHeight_one n 1).trans_lt hC)

/-- Invariance on both sides under the local maximal compact. -/
theorem kpInfiniteRadialBump_mul_mul (C : ℝ) {k k' : GeneralLinear n v.Completion}
    (hk : k ∈ kpInfiniteCompactAt n v) (hk' : k' ∈ kpInfiniteCompactAt n v)
    (g : GeneralLinear n v.Completion) :
    kpInfiniteRadialBump n v C (k * g * k') = kpInfiniteRadialBump n v C g := by
  rw [kpInfiniteRadialBump_apply, kpInfiniteRadialBump_apply, map_mul, map_mul, Units.val_mul,
    Units.val_mul]
  exact radialCutoff_mul_unitary 1 C (Units.isUnit _)
    ⟨_, (mem_kpInfiniteCompactAt_iff v k).mp hk⟩ ⟨_, (mem_kpInfiniteCompactAt_iff v k').mp hk'⟩

omit [NumberField K] in
theorem support_kpInfiniteRadialBump (C : ℝ) :
    Function.support (kpInfiniteRadialBump n v C) ⊆
      {g | radialHeight 1 (kpInfiniteComplexify n v g).val < C} := by
  intro g hg
  by_contra hle
  apply hg
  rw [kpInfiniteRadialBump_apply, radialCutoff, ite_eq_left (Units.isUnit _),
    Real.smoothTransition.zero_of_nonpos (by simp only [Set.mem_ofPred_eq, not_lt] at hle; linarith),
    Complex.ofReal_zero]

omit [NumberField K] in
theorem continuous_kpInfiniteHeight :
    Continuous fun g : GeneralLinear n v.Completion =>
      radialHeight 1 (kpInfiniteComplexify n v g).val := by
  have hΦ : Continuous fun g : GeneralLinear n v.Completion => (kpInfiniteComplexify n v g).val :=
    Units.continuous_val.comp (isClosedEmbedding_kpInfiniteComplexify n v).continuous
  rw [continuous_iff_continuousAt]
  intro g
  have hh : ContinuousAt (radialHeight 1) (kpInfiniteComplexify n v g).val :=
    (contDiffAt_radialHeight 1 (Units.isUnit (kpInfiniteComplexify n v g))).continuousAt
  exact ContinuousAt.comp (f := fun g : GeneralLinear n v.Completion =>
    (kpInfiniteComplexify n v g).val) (x := g) hh hΦ.continuousAt

/-- For every open neighbourhood `W` of the local maximal compact there is a radial bump,
positive at the identity, supported in `W`. -/
theorem exists_kpInfiniteRadialBump_support {W : Set (GeneralLinear n v.Completion)} (hW : IsOpen W)
    (hKW : kpInfiniteCompactAt n v ⊆ W) :
    ∃ C : ℝ, 2 * (n : ℝ) < C ∧ Function.support (kpInfiniteRadialBump n v C) ⊆ W := by
  let h := fun g : GeneralLinear n v.Completion => radialHeight 1 (kpInfiniteComplexify n v g).val
  have hc : Continuous h := continuous_kpInfiniteHeight n v
  let C0 : ℝ := 2 * (n : ℝ) + 1
  let D := tsupport (kpInfiniteRadialBump n v C0) \ W
  have hD : IsCompact D := (kpInfiniteRadialBump n v C0).hasCompactSupport.isCompact.diff hW
  have hgt : ∀ g ∈ D, 2 * (n : ℝ) < h g := by
    intro g hg
    by_contra hle
    push Not at hle
    exact hg.2 (hKW ((mem_kpInfiniteCompactAt_iff v g).mpr
      (unitary_of_radialHeight_le one_pos (Units.isUnit _) hle)))
  have hin (g : GeneralLinear n v.Completion) (hg : h g < C0) (hgW : g ∉ W) : g ∈ D :=
    ⟨subset_tsupport _ (fun h0 => (radialCutoff_pos 1 (Units.isUnit _) hg).ne' (by
      rw [← kpInfiniteRadialBump_apply, h0, Complex.zero_re])), hgW⟩
  rcases D.eq_empty_or_nonempty with hDe | hDne
  · refine ⟨C0, by linarith, fun g hg => ?_⟩
    by_contra hgW
    have := hin g (support_kpInfiniteRadialBump n v C0 hg) hgW
    rw [hDe] at this
    exact this
  · obtain ⟨g0, hg0, hmin⟩ := hD.exists_isMinOn hDne hc.continuousOn
    refine ⟨min (h g0) C0, lt_min (hgt g0 hg0) (by linarith), fun g hg => ?_⟩
    have hlt : h g < min (h g0) C0 := support_kpInfiniteRadialBump n v _ hg
    by_contra hgW
    have h1 := hmin (hin g (lt_of_lt_of_le hlt (min_le_right _ _)) hgW)
    have h2 := min_le_left (h g0) C0
    change h g0 ≤ h g at h1
    linarith

omit [NumberField K] in
/-- The radial bumps are smooth local tests. -/
theorem isSmoothInfiniteLocalTest_kpInfiniteRadialBump (C : ℝ) :
    IsSmoothInfiniteLocalTest v (kpInfiniteRadialBump n v C) := by
  constructor
  · intro hv
    let L : Matrix (Fin n) (Fin n) ℝ →L[ℝ] Matrix (Fin n) (Fin n) ℂ :=
      LinearMap.toContinuousLinearMap (Complex.ofRealCLM.toLinearMap.mapMatrix)
    have he : (fun x : (Matrix (Fin n) (Fin n) ℝ)ˣ => kpInfiniteRadialBump n v C
        (Matrix.GeneralLinearGroup.map (ringEquivRealOfIsReal hv).symm.toRingHom x)) =
        (radialCutoff 1 C ∘ L) ∘ (fun x => x.val) := by
      funext x
      change radialCutoff 1 C _ = radialCutoff 1 C _
      congr 1
      ext i j
      change extensionEmbedding v ((ringEquivRealOfIsReal hv).symm (x.val i j)) = ((x.val i j : ℝ) : ℂ)
      rw [← extensionEmbeddingOfIsReal_apply hv, ← ringEquivRealOfIsReal_apply,
        RingEquiv.apply_symm_apply]
    rw [he]
    exact ((contDiff_radialCutoff n one_pos C).comp L.contDiff).contMDiff.comp Units.contMDiff_val
  · intro hv
    have he : (fun x : (Matrix (Fin n) (Fin n) ℂ)ˣ => kpInfiniteRadialBump n v C
        (Matrix.GeneralLinearGroup.map (ringEquivComplexOfIsComplex hv).symm.toRingHom x)) =
        radialCutoff 1 C ∘ (fun x => x.val) := by
      funext x
      change radialCutoff 1 C _ = radialCutoff 1 C _
      congr 1
      ext i j
      change extensionEmbedding v ((ringEquivComplexOfIsComplex hv).symm (x.val i j)) = x.val i j
      rw [← ringEquivComplexOfIsComplex_apply hv, RingEquiv.apply_symm_apply]
    rw [he]
    exact (contDiff_radialCutoff n one_pos C).contMDiff.comp Units.contMDiff_val

end Bump

section Global
variable {r : ℕ}

private local instance {F : Type} [CommRing F] [TopologicalSpace F] (n : ℕ) :
    MeasurableSpace (GeneralLinear n F) := borel _
private local instance {F : Type} [CommRing F] [TopologicalSpace F] (n : ℕ) :
    BorelSpace (GeneralLinear n F) := ⟨rfl⟩
private local instance : SecondCountableTopology (InfiniteAdelicGL K (r+1)) :=
  infiniteGL_secondCountableTopology K (r+1)

variable (m : ∀ v : NumberField.InfinitePlace K, Measure (GeneralLinear (r+1) v.Completion))
  [∀ v, (m v).IsHaarMeasure]

private local instance bumpProductHaar :
    Measure.IsHaarMeasure (infiniteAdelicProductHaar K (r+1) m) :=
  isHaarMeasure_infiniteAdelicProductHaar K (r+1) m

/-- For a source spherical at infinity there are radii `C v > 2(r+1)` such that the square
powers of the radial bumps `kpInfiniteRadialBump (r+1) v (C v)` detect the source, for every
choice of local Haar measures at infinity. -/
theorem exists_kpRadialBumpSquarePowers [CompactSpace (AdeleQuotient K)] (S : KPLinearIndex K r)
    (hs : IsCuspidalRealizationSphericalAtInfinity S.val) :
    ∃ C : I → ℝ, (∀ v, 2 * ((r + 1 : ℕ) : ℝ) < C v) ∧
      KPTraceLinearPowers S
        (kpSquarePowerKernel m fun v => isSmoothInfiniteLocalTest_kpInfiniteRadialBump (r+1) v (C v))
        (haarScalarFactor (leftHaarMeasure K (r+1)) (infiniteAdelicProductHaar K (r+1) m)) := by
  obtain ⟨W, hW, hpow⟩ := exists_kpConcentratedSquarePowers m S hs
  choose C hC hsupp using fun v => exists_kpInfiniteRadialBump_support (r+1) v (hW v).1 (hW v).2
  exact ⟨C, hC, hpow _ _ (fun v x => kpInfiniteRadialBump_nonneg (r+1) v (C v) x)
    (fun v => kpInfiniteRadialBump_one_pos (r+1) v (hC v)) hsupp⟩

end Global

end Langlands.KazhdanPatterson
