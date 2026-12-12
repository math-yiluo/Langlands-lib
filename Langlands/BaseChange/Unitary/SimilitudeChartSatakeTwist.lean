import Langlands.BaseChange.Unitary.SimilitudeChartSatakeIntegral
import Langlands.BaseChange.Unitary.SimilitudeChartSpherical

/-! # Finiteness of Satake coefficients and multiplier twists in the chart products

See `SimilitudeChartSatakeTwist.md`.
-/

noncomputable section

set_option autoImplicit false

open MeasureTheory Topology TopologicalSpace Langlands.HarmonicAnalysis

namespace Langlands.BaseChange.Unitary

section CosetSum

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G]

/-- A function constant on the left cosets of an open subgroup of volume one, for a left
invariant measure, is integrable when its values on the cosets are summable. -/
theorem integrable_of_quotient (μ : Measure G) [μ.IsMulLeftInvariant]
    {U : Subgroup G} (hU : IsOpen (U : Set G)) (hμ : μ U = 1) [Countable (G ⧸ U)]
    {g : G → ℂ} {ĝ : G ⧸ U → ℂ} (hĝ : ∀ x : G, ĝ (QuotientGroup.mk x) = g x)
    (hsum : Summable ĝ) : Integrable g μ := by
  have : DiscreteTopology (G ⧸ U) := QuotientGroup.discreteTopology hU
  let s : G ⧸ U → Set G := fun q => QuotientGroup.mk ⁻¹' {q}
  have hm (q : G ⧸ U) : MeasurableSet (s q) :=
    ((isOpen_discrete {q}).preimage QuotientGroup.continuous_mk).measurableSet
  have hunion : (⋃ q, s q) = Set.univ := by
    ext x
    simp [s]
  have hconst (q : G ⧸ U) : ∀ x ∈ s q, g x = ĝ q := by
    intro x hx
    simp only [s, Set.mem_preimage, Set.mem_singleton_iff] at hx
    rw [← hx, hĝ]
  have hmeas (q : G ⧸ U) : μ (s q) = 1 := by
    have hset : s q = (fun h => q.out⁻¹ * h) ⁻¹' (U : Set G) := by
      ext x
      simp only [s, Set.mem_preimage, Set.mem_singleton_iff, SetLike.mem_coe]
      conv_lhs => rw [← QuotientGroup.out_eq' q]
      rw [eq_comm, QuotientGroup.eq]
    rw [hset, measure_preimage_mul, hμ]
  have hintegrable (q : G ⧸ U) : IntegrableOn g (s q) μ := by
    have h1 : IntegrableOn (fun _ => ĝ q) (s q) μ := by
      refine integrableOn_const ?_
      rw [hmeas]
      exact ENNReal.one_ne_top
    exact h1.congr_fun (fun x hx => (hconst q x hx).symm) (hm q)
  have hnorm : Summable fun q => ∫ x in s q, ‖g x‖ ∂μ := by
    have h1 (q : G ⧸ U) : ∫ x in s q, ‖g x‖ ∂μ = ‖ĝ q‖ := by
      rw [setIntegral_congr_fun (hm q) (fun x hx => by rw [hconst q x hx]), setIntegral_const,
        measureReal_def, hmeas, ENNReal.toReal_one, one_smul]
    simp_rw [h1]
    exact (summable_norm_iff (E := ℂ)).mpr hsum
  have hI : IntegrableOn g (⋃ q, s q) μ :=
    integrableOn_iUnion_of_summable_integral_norm hintegrable hnorm
  rwa [hunion, integrableOn_univ] at hI

end CosetSum

namespace SimilitudeModel

variable {S : Type*} [CommRing S] [TopologicalSpace S] {n : ℕ} (C : SimilitudeModel S n)

private theorem diag_mul_of_upper {R : Type*} [CommRing R] {A B : Matrix (Fin n) (Fin n) R}
    (hA : A.BlockTriangular id) (hB : B.BlockTriangular id) (j : Fin n) :
    (A * B) j j = A j j * B j j := by
  rw [Matrix.mul_apply, Finset.sum_eq_single j]
  · intro k _ hk
    rcases lt_or_gt_of_ne hk with h | h
    · rw [hA h, zero_mul]
    · rw [hB h, mul_zero]
  · intro h
    exact absurd (Finset.mem_univ j) h

/-- Multiplying a diagonal similitude on both sides by points of the unitriangular radical does
not change its diagonal entries. -/
theorem linearMatrix_mul_mul_apply_diag {u u' : C.G} (hu : u ∈ C.N) (hu' : u' ∈ C.N) (t : C.T)
    (j : Fin n) :
    C.linearMatrix (u * t.val * u') j j = C.linearMatrix t.val j j := by
  have hU : (C.linearMatrix u : Matrix (Fin n) (Fin n) C.M).BlockTriangular id := hu.1
  have hU' : (C.linearMatrix u' : Matrix (Fin n) (Fin n) C.M).BlockTriangular id := hu'.1
  have hT : (C.linearMatrix t.val : Matrix (Fin n) (Fin n) C.M).BlockTriangular id :=
    fun i k h => (C.mem_T_iff _).mp t.property h.ne'
  rw [map_mul, map_mul, Units.val_mul, Units.val_mul, diag_mul_of_upper (hU.mul hT) hU',
    diag_mul_of_upper hU hT, hu.2 j, hu'.2 j, one_mul, mul_one]

variable [IsTopologicalRing S] [T2Space S] [NeZero n]

/-- If `u t u'` lies in the hyperspecial level, with `u, u'` in the unitriangular radical and
`t` diagonal, then `t` lies in the hyperspecial level. -/
theorem mem_K_of_mul_mem_K {u u' : C.G} (hu : u ∈ C.N) (hu' : u' ∈ C.N) (t : C.T)
    (h : u * t.val * u' ∈ C.K.subgroup) : t.val ∈ C.K.subgroup := by
  have hdiag (s : C.T) (w : C.unitary.W) (i j : Fin n) (hij : i ≠ j) :
      (C.matrixUnit s.val).val w i j = 0 :=
    congrFun ((C.mem_T_iff _).mp s.property hij) w
  have hK : t.val ∈ C.K.subgroup ↔ (C.matrixUnit t.val).val ∈ C.unitary.order ∧
      (C.matrixUnit t⁻¹.val).val ∈ C.unitary.order := by
    rw [Subgroup.coe_inv, map_inv]
    exact Iff.rfl
  have h' : u'⁻¹ * t⁻¹.val * u⁻¹ ∈ C.K.subgroup := by
    have h2 := C.K.subgroup.inv_mem h
    rwa [mul_inv_rev, mul_inv_rev, ← mul_assoc, ← Subgroup.coe_inv] at h2
  have h1 : (C.matrixUnit (u * t.val * u')).val ∈ C.unitary.order := h.1
  have h2 : (C.matrixUnit (u'⁻¹ * t⁻¹.val * u⁻¹)).val ∈ C.unitary.order := h'.1
  have e1 (w : C.unitary.W) (j : Fin n) :
      (C.matrixUnit t.val).val w j j = (C.matrixUnit (u * t.val * u')).val w j j :=
    (congrFun (C.linearMatrix_mul_mul_apply_diag hu hu' t j) w).symm
  have e2 (w : C.unitary.W) (j : Fin n) :
      (C.matrixUnit t⁻¹.val).val w j j = (C.matrixUnit (u'⁻¹ * t⁻¹.val * u⁻¹)).val w j j :=
    (congrFun (C.linearMatrix_mul_mul_apply_diag (C.N.inv_mem hu') (C.N.inv_mem hu) t⁻¹ j)
      w).symm
  rw [hK]
  refine ⟨fun w i j => ?_, fun w i j => ?_⟩
  · by_cases hij : i = j
    · subst hij
      rw [e1]
      exact h1 w i i
    · rw [hdiag t w i j hij]
      exact zero_mem _
  · by_cases hij : i = j
    · subst hij
      rw [e2]
      exact h2 w i i
    · rw [hdiag t⁻¹ w i j hij]
      exact zero_mem _

end SimilitudeModel

section Chart

set_option synthInstance.maxHeartbeats 150000
set_option maxHeartbeats 1800000

attribute [local instance high] SimilitudeModel.borelMeasurableSpace
attribute [local instance] SimilitudeModel.borelSpace

variable {F₀ : Type*} [Field F₀] [CharZero F₀] [TopologicalSpace F₀] [ValuativeRel F₀]
  [IsNonarchimedeanLocalField F₀] {I : Type*} [Fintype I]
  {F : I → Type*} [∀ i, Field (F i)] [∀ i, CharZero (F i)] [∀ i, Algebra F₀ (F i)]
  [∀ i, TopologicalSpace (F i)] [∀ i, ValuativeRel (F i)]
  [∀ i, IsNonarchimedeanLocalField (F i)]
  {n : ℕ} [NeZero n] (D : SimilitudeChartDatum (F₀ := F₀) F n)

namespace SimilitudeChartDatum

omit [Fintype I] in
/-- The Iwasawa components of the product torus are determined modulo the product level. -/
theorem torusι₀_mem_K₀_of_mul_mem {v v' : D.N₀} {s : D.T₀}
    (h : D.radicalι₀ v * D.torusι₀ s * D.radicalι₀ v' ∈ D.K₀) : D.torusι₀ s ∈ D.K₀ := by
  intro i _
  exact (D.relative i).base.mem_K_of_mul_mem_K (v i).property (v' i).property (s i)
    (h i (Set.mem_univ i))

omit [Fintype I] in
theorem torusι₀_inv_mul_mem_K₀_of_mem {x : D.P₀} {t t' : D.T₀} {u u' : D.N₀}
    (h : x⁻¹ * (D.torusι₀ t * D.radicalι₀ u) ∈ D.K₀)
    (h' : x⁻¹ * (D.torusι₀ t' * D.radicalι₀ u') ∈ D.K₀) :
    D.torusι₀ (t⁻¹ * t') ∈ D.K₀ := by
  have h2 := D.K₀.mul_mem (D.K₀.inv_mem h) h'
  have e : (x⁻¹ * (D.torusι₀ t * D.radicalι₀ u))⁻¹ * (x⁻¹ * (D.torusι₀ t' * D.radicalι₀ u')) =
      D.radicalι₀ u⁻¹ * D.torusι₀ (t⁻¹ * t') * D.radicalι₀ u' := by
    simp only [map_mul, map_inv]
    group
  rw [e] at h2
  exact D.torusι₀_mem_K₀_of_mul_mem h2

/-- A test function on the product has nonzero Satake coefficients on only finitely many
classes of the product torus modulo its level. -/
theorem finite_satakeCoefficient₀_ne_zero (F : SchwartzBruhat D.P₀) :
    {q : D.T₀ ⧸ D.K₀.comap D.torusι₀ | ∃ t : D.T₀,
      (t : D.T₀ ⧸ D.K₀.comap D.torusι₀) = q ∧ D.satakeCoefficient₀ F t ≠ 0}.Finite := by
  classical
  let U : Subgroup D.T₀ := D.K₀.comap D.torusι₀
  have hK := D.isOpen_K₀
  have hc : IsCompact (tsupport (F : D.P₀ → ℂ)) := F.hasCompactSupport
  obtain ⟨s, -, hs⟩ := hc.elim_nhds_subcover (fun x => {y : D.P₀ | x⁻¹ * y ∈ D.K₀}) fun x _ => by
      refine (hK.preimage (by fun_prop : Continuous fun y : D.P₀ => x⁻¹ * y)).mem_nhds ?_
      show x⁻¹ * x ∈ D.K₀
      rw [inv_mul_cancel]
      exact D.K₀.one_mem
  let S (x : D.P₀) : Set (D.T₀ ⧸ U) :=
    {q | ∃ t : D.T₀, ∃ u : D.N₀, (t : D.T₀ ⧸ U) = q ∧
      x⁻¹ * (D.torusι₀ t * D.radicalι₀ u) ∈ D.K₀}
  have hS (x : D.P₀) : (S x).Subsingleton := by
    rintro _ ⟨t, u, rfl, h⟩ _ ⟨t', u', rfl, h'⟩
    exact QuotientGroup.eq.mpr (D.torusι₀_inv_mul_mem_K₀_of_mem h h')
  refine (s.finite_toSet.biUnion fun x _ => (hS x).finite).subset ?_
  rintro _ ⟨t, rfl, ht⟩
  obtain ⟨u, hu⟩ : ∃ u : D.N₀, F (D.torusι₀ t * D.radicalι₀ u) ≠ 0 := by
    by_contra! hne
    apply ht
    simp only [satakeCoefficient₀, hne, integral_zero, zero_mul]
  have hmem := hs (subset_tsupport _ hu)
  rw [Set.mem_iUnion₂] at hmem
  obtain ⟨x, hx, hxu⟩ := hmem
  exact Set.mem_biUnion hx ⟨t, u, rfl, hxu⟩

/-- The Satake coefficients of a bi-invariant test function against an unramified character are
integrable on the product torus. -/
theorem integrable_satakeCoefficient₀_mul {F : SchwartzBruhat D.P₀}
    (hF : F ∈ Hecke.TestFunction.biInvariant D.K₀ D.K₀)
    (ψ : D.T₀ →* ℂˣ) (hψ : ∀ t, D.torusι₀ t ∈ D.K₀ → ψ t = 1) :
    Integrable (fun t => D.satakeCoefficient₀ F t * (ψ t : ℂ))
      (Measure.pi fun i => (D.relative i).base.torusHaar) := by
  classical
  have hsc := D.secondCountableTopology_T₀
  have hσ := fun i => (D.relative i).base.sigmaFinite_torusHaar
  have hB := D.borelSpace_T₀
  let U : Subgroup D.T₀ := D.K₀.comap D.torusι₀
  let g : D.T₀ → ℂ := fun t => D.satakeCoefficient₀ F t * (ψ t : ℂ)
  have hg (t k : D.T₀) (hk : k ∈ U) : g (t * k) = g t := by
    simp only [g, map_mul, hψ k hk, mul_one]
    rw [D.satakeCoefficient₀_mul_of_mem_K hF t k hk]
  let ĝ : D.T₀ ⧸ U → ℂ := Quotient.lift g fun a b hab => by
    have hab' : a⁻¹ * b ∈ U := QuotientGroup.leftRel_apply.mp hab
    rw [← hg a (a⁻¹ * b) hab', mul_inv_cancel_left]
  have hĝ (x : D.T₀) : ĝ (x : D.T₀ ⧸ U) = g x := rfl
  have hcountT : Countable (D.T₀ ⧸ U) := countable_quotient_of_isOpen D.isOpen_comap_K₀
  have : ∀ i, MeasurableMul (D.relative i).base.T := fun i => inferInstance
  have : ∀ i, (D.relative i).base.torusHaar.IsMulLeftInvariant := fun i => by
    unfold SimilitudeModel.torusHaar; infer_instance
  have := Measure.pi.isMulLeftInvariant (μ := fun i => (D.relative i).base.torusHaar)
  refine integrable_of_quotient _ D.isOpen_comap_K₀ D.pi_torusHaar_comap_K₀ hĝ ?_
  have hfin := D.finite_satakeCoefficient₀_ne_zero F
  refine summable_of_ne_finset_zero (s := hfin.toFinset) fun q hq => ?_
  obtain ⟨t, rfl⟩ := QuotientGroup.mk_surjective q
  rw [Set.Finite.mem_toFinset] at hq
  change g t = 0
  by_contra h0
  exact hq ⟨t, rfl, fun h => h0 (by simp [g, h])⟩

/-- The test function `x ↦ F x (ω (ν₀ x) - 1)`, for a character `ω` of the multiplier group. -/
def multiplierTwist (ω : D.A₀ →* ℂˣ) (F : D.P₀ → ℂ) : D.P₀ → ℂ :=
  fun x => F x * ((ω (D.ν₀ x) : ℂ) - 1)

theorem multiplierTwist_mem (ω : D.A₀ →* ℂˣ) (hω : ∀ k ∈ D.K₀, ω (D.ν₀ k) = 1)
    (F : SchwartzBruhat D.P₀) : D.multiplierTwist ω F ∈ schwartzBruhatSubmodule D.P₀ := by
  have hloc : IsLocallyConstant fun x : D.P₀ => ((ω (D.ν₀ x) : ℂ) - 1) := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro x
    have hn : {y : D.P₀ | x⁻¹ * y ∈ D.K₀} ∈ 𝓝 x := by
      refine (D.isOpen_K₀.preimage (by fun_prop : Continuous fun y : D.P₀ => x⁻¹ * y)).mem_nhds ?_
      show x⁻¹ * x ∈ D.K₀
      rw [inv_mul_cancel]
      exact D.K₀.one_mem
    filter_upwards [hn] with y hy
    have hy' : y = x * (x⁻¹ * y) := (mul_inv_cancel_left x y).symm
    rw [hy', map_mul, map_mul, hω _ hy, mul_one]
  exact ⟨F.locallyConstant.comp₂ hloc (· * ·), F.hasCompactSupport.mul_right⟩

/-- `multiplierTwist` as a test function. -/
def multiplierTwistTest (ω : D.A₀ →* ℂˣ) (hω : ∀ k ∈ D.K₀, ω (D.ν₀ k) = 1)
    (F : SchwartzBruhat D.P₀) : SchwartzBruhat D.P₀ :=
  ⟨D.multiplierTwist ω F, D.multiplierTwist_mem ω hω F⟩

theorem multiplierTwistTest_apply (ω : D.A₀ →* ℂˣ) (hω : ∀ k ∈ D.K₀, ω (D.ν₀ k) = 1)
    (F : SchwartzBruhat D.P₀) (x : D.P₀) :
    D.multiplierTwistTest ω hω F x = F x * ((ω (D.ν₀ x) : ℂ) - 1) := rfl

theorem multiplierTwistTest_mem_biInvariant (ω : D.A₀ →* ℂˣ)
    (hω : ∀ k ∈ D.K₀, ω (D.ν₀ k) = 1) {F : SchwartzBruhat D.P₀}
    (hF : F ∈ Hecke.TestFunction.biInvariant D.K₀ D.K₀) :
    D.multiplierTwistTest ω hω F ∈ Hecke.TestFunction.biInvariant D.K₀ D.K₀ := by
  refine ⟨fun k x => ?_, fun l x => ?_⟩
  · rw [multiplierTwistTest_apply, multiplierTwistTest_apply, hF.1 k x, map_mul, map_mul,
      hω k k.property, one_mul]
  · rw [multiplierTwistTest_apply, multiplierTwistTest_apply, hF.2 l x, map_mul, map_mul,
      hω l l.property, mul_one]

/-- The Satake coefficients of the multiplier twist. -/
theorem satakeCoefficient₀_multiplierTwist (ω : D.A₀ →* ℂˣ) (F : D.P₀ → ℂ) (t : D.T₀) :
    D.satakeCoefficient₀ (D.multiplierTwist ω F) t =
      ((ω (D.ν₀ (D.torusι₀ t)) : ℂ) - 1) * D.satakeCoefficient₀ F t := by
  have h (u : D.N₀) : D.multiplierTwist ω F (D.torusι₀ t * D.radicalι₀ u) =
      F (D.torusι₀ t * D.radicalι₀ u) * ((ω (D.ν₀ (D.torusι₀ t)) : ℂ) - 1) := by
    simp only [multiplierTwist, map_mul D.ν₀, D.ν₀_radicalι₀, mul_one]
  simp only [satakeCoefficient₀, h, integral_mul_const]
  ring

/-- The Satake transform of the multiplier twist is the difference of two Satake transforms. -/
theorem satakeTransform₀_multiplierTwist (ω : D.A₀ →* ℂˣ) (hω : ∀ k ∈ D.K₀, ω (D.ν₀ k) = 1)
    {F : SchwartzBruhat D.P₀} (hF : F ∈ Hecke.TestFunction.biInvariant D.K₀ D.K₀)
    (χ : D.T₀ →* ℂˣ) (hχ : ∀ t, D.torusι₀ t ∈ D.K₀ → χ t = 1) :
    D.satakeTransform₀ (D.multiplierTwist ω F) χ =
      D.satakeTransform₀ F (χ * ω.comp (D.ν₀.comp D.torusι₀)) - D.satakeTransform₀ F χ := by
  have hχω : ∀ t, D.torusι₀ t ∈ D.K₀ → (χ * ω.comp (D.ν₀.comp D.torusι₀)) t = 1 := by
    intro t ht
    rw [MonoidHom.mul_apply, hχ t ht, MonoidHom.comp_apply, MonoidHom.comp_apply, hω _ ht,
      mul_one]
  unfold satakeTransform₀
  rw [← integral_sub (D.integrable_satakeCoefficient₀_mul hF _ hχω)
    (D.integrable_satakeCoefficient₀_mul hF χ hχ)]
  congr 1
  funext t
  rw [satakeCoefficient₀_multiplierTwist, MonoidHom.mul_apply, Units.val_mul,
    MonoidHom.comp_apply, MonoidHom.comp_apply]
  ring

end SimilitudeChartDatum

end Chart

end Langlands.BaseChange.Unitary
