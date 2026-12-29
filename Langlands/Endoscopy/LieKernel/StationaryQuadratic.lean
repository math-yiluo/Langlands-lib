import Langlands.Endoscopy.LieKernel.StationaryGeometry
import Langlands.Endoscopy.LieKernel.FourierProof

/-! # Uniform truncation of quadratic Gauss integrals -/

noncomputable section

namespace Langlands.Endoscopy.LieKernel.StationaryGauss

open Filter _root_.Topology MeasureTheory HarmonicAnalysis HarmonicAnalysis.UnitConjugation Theta
open scoped ENNReal

universe u v

section Scaling

variable {F : Type u} [NontriviallyNormedField F] [LocallyCompactSpace F]

/-- A compact set of nonzero representatives up to squares, allowing repetitions. -/
private theorem compact_scalars : ∃ K : Set F, IsCompact K ∧ 0 ∉ K ∧
    ∀ a : F, a ≠ 0 → ∃ t : F, t ≠ 0 ∧ a * t ^ 2 ∈ K := by
  obtain ⟨b, hb⟩ := NormedField.exists_one_lt_norm F
  let : ProperSpace F := ProperSpace.of_nontriviallyNormedField_of_weaklyLocallyCompactSpace F
  have hb0 := norm_pos_iff.mp (zero_lt_one.trans hb)
  let K := Metric.closedBall (0 : F) (‖b‖ ^ 2) ∩ {v : F | 1 ≤ ‖v‖}
  refine ⟨K, (isCompact_closedBall _ _).inter_right (isClosed_le continuous_const
    continuous_norm), fun h => ?_, fun a ha => ?_⟩
  · have h0 : 1 ≤ ‖(0 : F)‖ := h.2
    rw [norm_zero] at h0
    exact one_pos.not_ge h0
  obtain ⟨n, hn, hn'⟩ := exists_mem_Ico_zpow (norm_pos_iff.mpr ha) (one_lt_pow₀ hb (by decide : 2 ≠ 0))
  refine ⟨(b ^ n)⁻¹, inv_ne_zero (zpow_ne_zero n hb0), ?_⟩
  have hbn : 0 < (‖b‖ ^ 2) ^ n := by positivity
  rw [zpow_add₀ (by positivity : ‖b‖ ^ 2 ≠ 0), zpow_one] at hn'
  have he : ‖a * (b ^ n)⁻¹ ^ 2‖ = ‖a‖ / (‖b‖ ^ 2) ^ n := by
    rw [norm_mul, norm_pow, norm_inv, norm_zpow, inv_pow, div_eq_mul_inv,
      sq, sq, mul_zpow]
  constructor
  · rw [Metric.mem_closedBall, dist_zero_right, he, div_le_iff₀ hbn, mul_comm]
    exact hn'.le
  · change 1 ≤ ‖a * (b ^ n)⁻¹ ^ 2‖
    rwa [he, one_le_div hbn]

variable {V : Type v} [AddCommGroup V] [Module F V] [TopologicalSpace V]
  [ContinuousSMul F V] [LocallyCompactSpace V]

/-- A continuous homogeneous size function separating zero has compact sublevel sets.
The first coordinate on the compact shell stays nonzero on the rescaled sublevel set. -/
theorem compact_sublevel (α : AbsoluteValue F ℝ) (hα : Continuous α)
    (N : V → ℝ) (hN : Continuous N) (hpos : ∀ v, 0 ≤ N v) (hzero : ∀ v, N v = 0 → v = 0)
    (hsmul : ∀ (a : F) v, N (a • v) = α a * N v) (r : ℝ) :
    IsCompact {v | N v ≤ r} := by
  obtain ⟨K, hK, hK0, hscale⟩ := StationaryAlgebra.compact_shell (F := F) (V := V)
  let C := K ∩ {p : F × V | N p.2 ≤ α p.1 * r}
  have hc : IsCompact C := hK.inter_right (isClosed_le (hN.comp continuous_snd)
    ((hα.comp continuous_fst).mul continuous_const))
  have hn : ∀ p ∈ C, p.1 ≠ 0 := by
    rintro ⟨a, v⟩ ⟨hk, hv⟩ ha
    change a = 0 at ha
    change N v ≤ α a * r at hv
    rw [ha, map_zero, zero_mul] at hv
    rw [ha, hzero _ (le_antisymm hv (hpos _))] at hk
    exact hK0 hk
  have ht : ContinuousOn (fun p : F × V => p.1⁻¹ • p.2) C :=
    (continuous_fst.continuousOn.inv₀ hn).smul continuous_snd.continuousOn
  apply (hc.image_of_continuousOn ht).of_isClosed_subset (isClosed_le hN continuous_const)
  intro w hw
  obtain ⟨a, ha, hk⟩ := hscale w
  refine ⟨(a, a • w), ⟨hk, ?_⟩, inv_smul_smul₀ ha w⟩
  change N (a • w) ≤ α a * r
  rw [hsmul]
  exact mul_le_mul_of_nonneg_left hw (α.nonneg a)

end Scaling

section Integrals

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F]
  {V : Type v} [AddCommGroup V] [Module F V] [FiniteDimensional F V]
  [TopologicalSpace V] [IsModuleTopology F V]

/-- Quadratic character with associated symmetric form `a q`. -/
def phase (ψ : UnitaryAdditiveCharacter F) (q : LinearMap.BilinForm F V) (a : F) (x : V) : ℂ :=
  ψ.complex (a * q x x / 2)

omit [ValuativeRel F] [IsNonarchimedeanLocalField F] [FiniteDimensional F V]
  [TopologicalSpace V] [IsModuleTopology F V] in
/-- Polarization of the half-quadratic phase. -/
theorem polar_phase (ψ : UnitaryAdditiveCharacter F) (q : LinearMap.BilinForm F V)
    (hs : q.IsSymm) (a : F) :
    secondDegreeBicharacter (phase ψ q a) = fun x y => ψ.complex (a * q x y) := by
  funext x y
  simp only [secondDegreeBicharacter, phase, ← AddChar.map_neg_eq_inv, ← AddChar.map_add_eq_mul]
  congr 1
  simp only [map_add, LinearMap.add_apply, hs.eq y x]
  ring

omit [CharZero F] in
private theorem local_phase (ψ : UnitaryAdditiveCharacter F) (q : LinearMap.BilinForm F V) :
    IsLocallyConstant (fun p : F × V => phase ψ q p.1 p.2) := by
  have hc := IsModuleTopology.continuous_bilinear_of_finite_left q
  exact (isLocallyConstant_of_continuous_addChar ψ.complex ψ.continuous_complex).comp_continuous
    ((continuous_fst.mul (hc.comp (continuous_snd.prodMk continuous_snd))).div_const 2)

/-- A nonzero multiple of a nonsingular symmetric form gives a character of second degree. -/
theorem phase_character (ψ : UnitaryAdditiveCharacter F) (q : LinearMap.BilinForm F V)
    (hs : q.IsSymm) (hn : q.Nondegenerate) {a : F} (ha : a ≠ 0) :
    IsCharacterOfSecondDegree (phase ψ q a) := by
  refine ⟨fun _ => ψ.norm_complex _, (local_phase ψ q).comp_continuous
    (continuous_const.prodMk continuous_id'), ?_⟩
  rw [polar_phase ψ q hs a]
  have hsa : (a • q).IsSymm := ⟨fun x y => congrArg (a * ·) (hs.eq x y)⟩
  have hna : (a • q).Nondegenerate :=
    ⟨fun x hx => hn.1 x fun y => (mul_eq_zero.mp (show a * q x y = 0 from hx y)).resolve_left ha,
      fun y hy => hn.2 y fun x => (mul_eq_zero.mp (show a * q x y = 0 from hy x)).resolve_left ha⟩
  exact isSelfDualBicharacter_pairingCharacter ψ hsa hna

omit [CharZero F] in
private theorem small_phase (ψ : UnitaryAdditiveCharacter F) (q : LinearMap.BilinForm F V)
    (K : Set F) (hK : IsCompact K) : ∃ M : AddSubgroup V, IsCompact (M : Set V) ∧
      IsOpen (M : Set V) ∧ ∀ b ∈ K, ∀ v ∈ M, phase ψ q b v = 1 := by
  have := compactOpenExhaustion_of_finiteDimensional F V
  have hsub : K ×ˢ ({0} : Set V) ⊆ {p : F × V | phase ψ q p.1 p.2 = 1} := by
    rintro ⟨b, v⟩ ⟨_, hv⟩
    change v = 0 at hv
    simp [phase, hv]
  obtain ⟨_, U, _, ho, h₁, h₂, h₃⟩ := generalized_tube_lemma hK isCompact_singleton
    ((local_phase ψ q).isOpen_fiber 1) hsub
  obtain ⟨M, hc, hm, hMU⟩ := CompactOpenExhaustion.exists_subset U
    (ho.mem_nhds (h₂ (Set.mem_singleton _)))
  exact ⟨M, hc, hm, fun b hb v hv => h₃ (show (b,v) ∈ _ ×ˢ U from ⟨h₁ hb, hMU hv⟩)⟩

private theorem scaled_annihilator (ψ : UnitaryAdditiveCharacter F) (q : LinearMap.BilinForm F V)
    (hs : q.IsSymm) (hn : q.Nondegenerate) (M : AddSubgroup V)
    (hMc : IsCompact (M : Set V)) (hMo : IsOpen (M : Set V))
    {a t : F} (ha : a ≠ 0) (ht : t ≠ 0) (htriv : ∀ v ∈ M, phase ψ q (a * t ^ 2) v = 1) :
    ∃ L : AddSubgroup V, IsCompact (L : Set V) ∧ IsOpen (L : Set V) ∧
      (∀ v ∈ L, phase ψ q a v = 1) ∧
      ∀ w ∈ (phase_character ψ q hs hn ha).isSelfDualBicharacter.annihilator (L : Set V),
        (a * t) • w ∈ (phase_character ψ q hs hn one_ne_zero).isSelfDualBicharacter.annihilator
          (M : Set V) := by
  have := IsModuleTopology.toContinuousSMul F V
  let e := LinearEquiv.smulOfNeZero F V t ht
  let L := M.map e.toAddEquiv.toAddMonoidHom
  have he : (L : Set V) = (fun v : V => t • v) '' (M : Set V) := rfl
  refine ⟨L, ?_, ?_, ?_, ?_⟩
  · rw [he]
    exact hMc.image (continuous_id.const_smul t)
  · rw [he]
    exact isOpenMap_smul₀ ht _ hMo
  · rintro _ ⟨v, hv, rfl⟩
    change phase ψ q a (t • v) = 1
    rw [← htriv v hv, phase, phase]
    simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
    congr 1
    ring
  · intro w hw v hv
    have h := hw (t • v) (show t • v ∈ L from ⟨v, hv, rfl⟩)
    simp only [polar_phase ψ q hs, map_smul, LinearMap.smul_apply, smul_eq_mul] at h
    simp only [polar_phase ψ q hs, one_mul, map_smul, smul_eq_mul, mul_assoc]
    exact h

variable [MeasurableSpace V] [BorelSpace V]

/-- For a fixed nonsingular quadratic phase, truncation to a compact open subgroup
containing the indicated ball is exact, uniformly over all nonzero dilations. -/
theorem integral_subgroup (ψ : UnitaryAdditiveCharacter F) (q : LinearMap.BilinForm F V)
    (hs : q.IsSymm) (hn : q.Nondegenerate) (N : V → ℝ) (hN : Continuous N)
    (hsmul : ∀ (a : F) v, N (a • v) = LocalField.residueNormalizedAbsoluteValue F a * N v) :
    ∃ C : ℝ, 0 < C ∧ ∀ (a : F) (r : ℝ), a ≠ 0 → 0 < r →
      C ≤ LocalField.residueNormalizedAbsoluteValue F a * r ^ 2 →
      ∀ L : AddSubgroup V, IsCompact (L : Set V) → IsOpen (L : Set V) →
      (∀ w, N w ≤ r → w ∈ L) →
      (∫ w in (L : Set V), phase ψ q a w ∂selfDualMeasure (secondDegreeBicharacter (phase ψ q a))) =
        weilIndex (phase ψ q a) := by
  let : NontriviallyNormedField F := LocalGalois.localNormedField F
  have := IsModuleTopology.isTopologicalAddGroup F V
  have := locallyCompactSpace_of_finiteDimensional F V
  have := secondCountableTopology_of_finiteDimensional F V
  have := compactOpenExhaustion_of_finiteDimensional F V
  let α := LocalField.residueNormalizedAbsoluteValue F
  obtain ⟨K, hK, hK0, ht⟩ := compact_scalars (F := F)
  obtain ⟨d, hd, hmin⟩ := hK.exists_forall_le'
    (Plancherel.continuous_residueNormalizedAbsoluteValue F).continuousOn (a := 0)
    (fun b hb => α.pos (fun h => hK0 (h ▸ hb)))
  obtain ⟨M, hMc, hMo, hM⟩ := small_phase ψ q K hK
  have hcompact := (phase_character ψ q hs hn one_ne_zero).isCompact_annihilator hMc hMo
  obtain ⟨b, hb⟩ := (hcompact.image (hN.pow 2)).bddAbove
  refine ⟨(max b 1) / d, div_pos (lt_max_of_lt_right one_pos) hd, ?_⟩
  intro a r ha hr hr' L hLc hLo hL
  have hf := phase_character ψ q hs hn ha
  obtain ⟨t, ht0, htk⟩ := ht a ha
  obtain ⟨T, hTc, hTo, hT, hscale⟩ := scaled_annihilator ψ q hs hn M hMc hMo ha ht0 (hM _ htk)
  have hTL : (hf.isSelfDualBicharacter.annihilator (T : Set V) : Set V) ⊆ L := by
    intro w hw
    apply hL
    have hb' : N ((a * t) • w) ^ 2 ≤ b := hb ⟨_, hscale w hw, rfl⟩
    have hle : α (a * t ^ 2) * (α a * N w ^ 2) ≤ α (a * t ^ 2) * (α a * r ^ 2) := by
      calc
        _ = N ((a * t) • w) ^ 2 := by rw [hsmul, map_mul, map_mul, map_pow]; ring
        _ ≤ b := hb'
        _ ≤ max b 1 := le_max_left _ _
        _ ≤ α a * r ^ 2 * d := (div_le_iff₀ hd).mp hr'
        _ ≤ α (a * t ^ 2) * (α a * r ^ 2) := by
          rw [mul_comm (α (a * t ^ 2))]
          exact mul_le_mul_of_nonneg_left (hmin _ htk) (mul_nonneg (α.nonneg a) (sq_nonneg r))
    have hsq := le_of_mul_le_mul_left
      (le_of_mul_le_mul_left hle (hd.trans_le (hmin _ htk))) (α.pos ha)
    exact le_of_sq_le_sq hsq hr.le
  have := isAddHaarMeasure_selfDualMeasure hf.isSelfDualBicharacter
  rw [setIntegral_eq_weilIndex hf _ hTc hTo hT hLc hLo hTL,
    bicharacterFourierConstant_selfDualMeasure hf.isSelfDualBicharacter,
    Real.sqrt_one, Complex.ofReal_one, one_mul]

omit [MeasurableSpace V] [BorelSpace V] [CharZero F] in
/-- Closed balls of positive radius for a continuous ultrametric size function
are compact open additive subgroups. -/
theorem ball_subgroup (N : V → ℝ) (hN : Continuous N) (hpos : ∀ v, 0 ≤ N v)
    (hzero : ∀ v, N v = 0 → v = 0)
    (hsmul : ∀ (a : F) v, N (a • v) = LocalField.residueNormalizedAbsoluteValue F a * N v)
    (htri : ∀ v w, N (v + w) ≤ max (N v) (N w)) {r : ℝ} (hr : 0 < r) :
    ∃ L : AddSubgroup V, (L : Set V) = {v | N v ≤ r} ∧ IsCompact (L : Set V) ∧
      IsOpen (L : Set V) := by
  let : NontriviallyNormedField F := LocalGalois.localNormedField F
  have := IsModuleTopology.isTopologicalAddGroup F V
  have := IsModuleTopology.toContinuousSMul F V
  have := locallyCompactSpace_of_finiteDimensional F V
  have h0 : N 0 = 0 := by simpa using hsmul 0 0
  let L : AddSubgroup V :=
    { carrier := {v | N v ≤ r}
      zero_mem' := h0.le.trans hr.le
      add_mem' := fun {v w} hv hw => (htri v w).trans (max_le hv hw)
      neg_mem' := fun {v} hv => by
        have hneg : N (-v) = N v := by simpa using hsmul (-1) v
        exact hneg.le.trans hv }
  refine ⟨L, rfl, compact_sublevel _ (Plancherel.continuous_residueNormalizedAbsoluteValue F)
    N hN hpos hzero hsmul r, L.isOpen_of_mem_nhds (g := 0) ?_⟩
  exact mem_of_superset ((isOpen_lt hN continuous_const).mem_nhds (h0.trans_lt hr))
    (fun v hv => show N v ≤ r from le_of_lt hv)

end Integrals

end Langlands.Endoscopy.LieKernel.StationaryGauss
