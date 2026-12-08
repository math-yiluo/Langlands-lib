import Langlands.HarmonicAnalysis.UnitConjugation.IdentityDerivativeChartVolume
import Langlands.HarmonicAnalysis.UnitConjugation.SelfDualPairingTransport

/-! # Transport of self-dual and unit Haar measures along isomorphisms -/

noncomputable section

open MeasureTheory Measure Set Topology
open scoped NNReal ENNReal Pointwise

namespace Langlands.HarmonicAnalysis.UnitConjugation

section SelfDual

variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {V W : Type*} [AddCommGroup V] [AddCommGroup W] [Module F V] [Module F W]
  [FiniteDimensional F V] [FiniteDimensional F W]
  [TopologicalSpace V] [TopologicalSpace W] [IsModuleTopology F V] [IsModuleTopology F W]
  [MeasurableSpace V] [BorelSpace V] [MeasurableSpace W] [BorelSpace W]

/-- **Self-dual measures along isometries.** A linear isomorphism carrying one symmetric
nondegenerate form to another carries the self-dual measure of the first to that of the
second. -/
theorem map_pairingSelfDualMeasure_of_isometry (ψ : UnitaryAdditiveCharacter F)
    (B : LinearMap.BilinForm F V) (B' : LinearMap.BilinForm F W) (hB : B.IsSymm)
    (hnd : B.Nondegenerate) (e : V ≃ₗ[F] W) (he : ∀ x y, B' (e x) (e y) = B x y) :
    (pairingSelfDualMeasure ψ B).map e = pairingSelfDualMeasure ψ B' := by
  have hB' : B'.IsSymm := ⟨fun x y => by
    obtain ⟨x, rfl⟩ := e.surjective x
    obtain ⟨y, rfl⟩ := e.surjective y
    rw [he, he]
    exact hB.eq x y⟩
  have hnd' : B'.Nondegenerate := by
    refine (LinearMap.IsRefl.nondegenerate_iff_separatingLeft hB'.isRefl).2 fun x hx => ?_
    obtain ⟨x, rfl⟩ := e.surjective x
    have : x = 0 := ((LinearMap.IsRefl.nondegenerate_iff_separatingLeft hB.isRefl).1 hnd) x
      fun y => by rw [← he]; exact hx (e y)
    rw [this, map_zero]
  exact map_selfDualMeasure_pairing_of_modulus_eq_one ψ B B' hB hB' hnd hnd' e
    (LinearEquiv.refl F V) (fun x y => he x y) (by rw [LinearEquiv.det_refl, map_one])

end SelfDual

section Units

variable {C C' : Type*} [Ring C] [Ring C'] [TopologicalSpace C] [TopologicalSpace C']
  [IsTopologicalRing C] [IsTopologicalRing C'] [LocallyCompactSpace C] [LocallyCompactSpace C']
  [T2Space C] [T2Space C']
  [MeasurableSpace C] [BorelSpace C] [MeasurableSpace C'] [BorelSpace C']

omit [T2Space C] in
/-- **The left-multiplication modulus along a ring isomorphism.** A ring isomorphism that is a
homeomorphism preserves the modulus `distribHaarChar` of left multiplication by units. -/
theorem distribHaarChar_ringEquiv (e : C ≃+* C') (he : Continuous e) (he' : Continuous e.symm)
    (u : Cˣ) : distribHaarChar C' (Units.map e.toMonoidHom u) = distribHaarChar C u := by
  let ea : C ≃ₜ+ C' := { e.toAddEquiv with continuous_toFun := he, continuous_invFun := he' }
  let μ : Measure C := Measure.addHaar
  let μ' : Measure C' := μ.map ea
  have : μ'.IsAddHaarMeasure := ea.isAddHaarMeasure_map μ
  have : μ'.Regular := Measure.Regular.map ea.toHomeomorph
  obtain ⟨s, hsc, hs0⟩ := exists_compact_mem_nhds (0 : C)
  have hc : Continuous (ea : C → C') := he
  have hmeas' : ∀ t : Set C, IsCompact t → μ' (ea '' t) = μ t := by
    intro t ht
    rw [Measure.map_apply hc.measurable (ht.image hc).isClosed.measurableSet,
      Set.preimage_image_eq t ea.injective]
  have hpos : μ s ≠ 0 := (measure_pos_of_mem_nhds μ hs0).ne'
  have hfin : μ s ≠ ∞ := hsc.measure_lt_top.ne
  have himage : (Units.map e.toMonoidHom u) • (ea '' s) = ea '' (u • s) := by
    ext y
    simp only [mem_smul_set, mem_image]
    constructor
    · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      exact ⟨u • x, ⟨x, hx, rfl⟩, by simp [Units.smul_def, ea]⟩
    · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      exact ⟨ea x, ⟨x, hx, rfl⟩, by simp [Units.smul_def, ea]⟩
  apply distribHaarChar_eq_of_measure_smul_eq_mul (μ := μ') (s := ea '' s)
  · rw [hmeas' s hsc]
    exact hpos
  · rw [hmeas' s hsc]
    exact hfin
  · rw [himage, hmeas' _ (hsc.smul u), hmeas' s hsc]
    exact (distribHaarChar_mul μ u s).symm

omit [LocallyCompactSpace C] [LocallyCompactSpace C'] [T2Space C] [T2Space C']
  [MeasurableSpace C] [BorelSpace C] [MeasurableSpace C'] [BorelSpace C'] in
/-- The homeomorphism `Units.map e` of unit groups induced by a ring isomorphism `e` that is a
homeomorphism. -/
def unitsHomeomorphOfRingEquiv (e : C ≃+* C') (he : Continuous e) (he' : Continuous e.symm) :
    Cˣ ≃ₜ C'ˣ where
  toFun := Units.map e.toMonoidHom
  invFun := Units.map e.symm.toMonoidHom
  left_inv u := Units.ext (e.symm_apply_apply u.val)
  right_inv u := Units.ext (e.apply_symm_apply u.val)
  continuous_toFun :=
    Units.continuous_iff.2 ⟨he.comp Units.continuous_val, he.comp Units.continuous_coe_inv⟩
  continuous_invFun :=
    Units.continuous_iff.2 ⟨he'.comp Units.continuous_val, he'.comp Units.continuous_coe_inv⟩

omit [IsTopologicalRing C] [IsTopologicalRing C'] [LocallyCompactSpace C]
  [LocallyCompactSpace C'] [T2Space C] [T2Space C']
  [MeasurableSpace C] [BorelSpace C] [MeasurableSpace C'] [BorelSpace C'] in
theorem unitsHomeomorphOfRingEquiv_apply (e : C ≃+* C') (he : Continuous e)
    (he' : Continuous e.symm) (u : Cˣ) :
    unitsHomeomorphOfRingEquiv e he he' u = Units.map e.toMonoidHom u :=
  rfl

variable [MeasurableSpace Cˣ] [BorelSpace Cˣ] [MeasurableSpace C'ˣ] [BorelSpace C'ˣ]

omit [T2Space C] in
/-- **Unit Haar measures along a ring isomorphism.** For a ring isomorphism `e : C ≃+* C'` that
is a homeomorphism, and open embeddings of the unit groups, the unit Haar measure of `μ` is
carried by `Units.map e` to the unit Haar measure of `μ.map e`. -/
theorem map_unitHaarOfAdditive_ringEquiv (e : C ≃+* C') (he : Continuous e)
    (he' : Continuous e.symm) (hval : IsOpenEmbedding (Units.val : Cˣ → C))
    (hval' : IsOpenEmbedding (Units.val : C'ˣ → C')) (μ : Measure C) :
    (unitHaarOfAdditive C μ).map (Units.map e.toMonoidHom) = unitHaarOfAdditive C' (μ.map e) := by
  let ue := unitsHomeomorphOfRingEquiv e he he'
  let um : Cˣ ≃ᵐ C'ˣ := ue.toMeasurableEquiv
  have hval_m := hval.measurableEmbedding
  have hval'_m := hval'.measurableEmbedding
  have he_m : Measurable e := he.measurable
  have hcomap : (μ.map e).comap (Units.val : C'ˣ → C') =
      (μ.comap (Units.val : Cˣ → C)).map um := by
    ext T hT
    rw [Measure.map_apply um.measurable hT, hval'_m.comap_apply, hval_m.comap_apply,
      Measure.map_apply he_m (hval'_m.measurableSet_image' hT)]
    congr 1
    ext x
    simp only [mem_image, mem_preimage]
    constructor
    · rintro ⟨u', hu', hx⟩
      refine ⟨Units.map e.symm.toMonoidHom u', ?_, ?_⟩
      · change ue (ue.symm u') ∈ T
        rwa [Homeomorph.apply_symm_apply]
      · change e.symm u'.val = x
        rw [hx, e.symm_apply_apply]
    · rintro ⟨u, hu, rfl⟩
      exact ⟨um u, hu, rfl⟩
  ext S hS
  change (unitHaarOfAdditive C μ).map um S = _
  rw [Measure.map_apply um.measurable hS]
  unfold unitHaarOfAdditive
  rw [withDensity_apply _ (um.measurable hS), withDensity_apply _ hS, hcomap,
    um.restrict_map, lintegral_map_equiv]
  refine lintegral_congr fun u => ?_
  change _ = ((distribHaarChar C' (Units.map e.toMonoidHom u) : ℝ≥0) : ℝ≥0∞)⁻¹
  rw [distribHaarChar_ringEquiv e he he' u]

end Units

end Langlands.HarmonicAnalysis.UnitConjugation
