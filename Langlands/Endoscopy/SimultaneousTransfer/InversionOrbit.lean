import Langlands.Endoscopy.SimultaneousTransfer.Inversion
import Langlands.HarmonicAnalysis.RowTensorDecompositionProof

/-! # Independent prescription of twisted torus orbital integrals -/

noncomputable section
namespace Langlands.Endoscopy.SimultaneousTransfer.Inversion

open MeasureTheory HarmonicAnalysis KazhdanPatterson

variable {F : Type} [Field F]

@[simp] theorem cls_rep (a : Classes F) : cls (rep a) = a :=
  congrArg Additive.ofMul (Quadratic.rep_spec a.toMul)

theorem conjugate_iff (p q : Fˣ) : (space F).IsConjugate ⊤ p q ↔ cls p = cls q := by
  constructor
  · rintro ⟨x, _, rfl⟩
    rw [conj_eq]
    apply congrArg Additive.ofMul
    exact QuotientGroup.eq.mpr ⟨x⁻¹, (inv_mul_cancel_left p (x⁻¹ ^ 2)).symm⟩
  · intro h
    obtain ⟨x, hx⟩ := Quadratic.exists_sq (a := p) (b := q) (Additive.ofMul.injective h)
    exact ⟨x⁻¹, Subgroup.mem_top _, by rw [conj_eq, inv_inv, hx]⟩

variable [CharZero F]

theorem centralizer_card (p : Fˣ) : Nat.card ((space F).centralizer p) = 2 := by
  have h : ((space F).centralizer p : Set Fˣ) = {1, -1} := by
    ext x
    change (space F).conj x p = p ↔ x = 1 ∨ x = -1
    rw [conj_eq, mul_eq_left, inv_pow, inv_eq_one]
    simp only [← Units.val_inj, Units.val_neg, Units.val_one, Units.val_pow_eq_pow_val,
      sq_eq_one_iff]
  have hne : (1 : Fˣ) ≠ -1 := by
    intro e
    have h' : (1 : F) = -1 := congrArg Units.val e
    norm_num at h'
  change Nat.card ↥((space F).centralizer p : Set Fˣ) = 2
  rw [Nat.card_coe_set_eq ((space F).centralizer p : Set Fˣ), h, Set.ncard_pair hne]

variable [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]

omit [CharZero F] in
theorem classes_nontrivial (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] : Nontrivial (Classes F) := by
  obtain ⟨π, hp, hπ⟩ := FML.ord_surjective_nonzero F 1
  refine ⟨cls (1 : Fˣ), cls (Units.mk0 π hp), fun h => ?_⟩
  obtain ⟨y, hy⟩ := Quadratic.exists_sq (a := (1 : Fˣ)) (b := Units.mk0 π hp)
    (Additive.ofMul.injective h)
  have he : π = y.val * y.val := by
    rw [one_mul, sq] at hy
    exact congrArg Units.val hy
  rw [he, FML.ord_mul, FML.ord_of_ne_zero F y.ne_zero, ← WithTop.coe_add,
    WithTop.coe_inj] at hπ
  omega

theorem root_ne_zero (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] : root F ≠ 0 :=
  Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr
    ((LocalField.residueNormalizedAbsoluteValue F).pos (by norm_num : (2 : F) ≠ 0))).ne'

variable [MeasurableSpace Fˣ] [BorelSpace Fˣ] (dg : Measure Fˣ) [dg.IsHaarMeasure]

theorem orbital_conj (p x : Fˣ) : orbital dg ((space F).conj x p) = orbital dg p := by
  apply LinearMap.ext
  intro f
  change root F • (∫ y, f ((space F).conj y ((space F).conj x p)) ∂dg) =
    root F • (∫ y, f ((space F).conj y p) ∂dg)
  simp only [← TwistedSpace.conj_mul]
  exact congrArg (root F • ·) (integral_mul_left_eq_self (μ := dg)
    (fun y => f ((space F).conj y p)) x)

/-- A compact open subset of one orbit gives a test with one nonzero orbital. -/
theorem separating_test (a : Classes F) :
    ∃ f : SchwartzBruhat Fˣ, orbital dg (rep a) f ≠ 0 ∧
      ∀ b : Classes F, b ≠ a → orbital dg (rep b) f = 0 := by
  have := LocalFieldTopology.t2Space F
  have := LocalFieldTopology.units_locallyCompactSpace F
  have := LocalFieldTopology.units_totallyDisconnectedSpace F
  let c := fun x => (space F).conj x (rep a)
  have hp : IsProperMap c := by
    simp only [c, conj_eq]
    exact (Homeomorph.mulLeft (rep a)).isProperMap.comp
      ((kpTrace_isProperMap_pow (by decide : 0 < 2)).comp (Homeomorph.inv Fˣ).isProperMap)
  have ho : IsOpenMap c := by
    simp only [c, conj_eq]
    exact (Homeomorph.mulLeft (rep a)).isOpenMap.comp
      ((LocalField.powerMapProperties_units_field F (by decide : 2 ≠ 0)).2.comp
        (Homeomorph.inv Fˣ).isOpenMap)
  obtain ⟨U, hUc, hU, h1, hsub⟩ := exists_compact_clopen
    (ho.isOpen_range.mem_nhds (Set.mem_range_self (f := c) 1))
  let f : SchwartzBruhat Fˣ := ⟨U.indicator (fun _ => 1),
    ((LocallyConstant.const Fˣ (1 : ℂ)).indicator hU).isLocallyConstant,
    HasCompactSupport.of_support_subset_isCompact hUc Set.support_indicator_subset⟩
  refine ⟨f, ?_, ?_⟩
  · have hV := hU.isOpen.preimage hp.continuous
    have hpos : 0 < dg (c ⁻¹' U) := hV.measure_pos dg ⟨1, h1⟩
    have hn : dg.real (c ⁻¹' U) ≠ 0 :=
      (ENNReal.toReal_pos hpos.ne' (hp.isCompact_preimage hUc).measure_ne_top).ne'
    change root F • (∫ x, (c ⁻¹' U).indicator (fun _ => (1 : ℂ)) x ∂dg) ≠ 0
    rw [integral_indicator_const _ hV.measurableSet, Complex.real_smul, smul_eq_mul, mul_one]
    exact mul_ne_zero (root_ne_zero F) (Complex.ofReal_ne_zero.mpr hn)
  · intro b hba
    have hz (x : Fˣ) : f ((space F).conj x (rep b)) = 0 := by
      exact Set.indicator_of_notMem (s := U) (a := (space F).conj x (rep b)) (by
        intro hx
        obtain ⟨y, hy⟩ := hsub hx
        have hb := (conjugate_iff (rep b) _).mp ⟨x, Subgroup.mem_top _, rfl⟩
        have ha := (conjugate_iff (rep a) _).mp ⟨y, Subgroup.mem_top _, hy⟩
        exact hba (by simpa using hb.trans ha.symm)) (fun _ => (1 : ℂ))
    change root F • (∫ x, f ((space F).conj x (rep b)) ∂dg) = 0
    simp only [hz, integral_zero, smul_zero]

/-- The normalized orbital values on the square classes are independent coordinates. -/
theorem orbit : OrbitStatement := by
  intro K _ _ _ _ _ _ _ μ _
  refine ⟨conjugate_iff, centralizer_card, ?_, classes_nontrivial K, ?_⟩
  · intro p
    obtain ⟨x, _, hx⟩ := (conjugate_iff p (rep (cls p))).mpr (cls_rep _).symm
    rw [← hx, orbital_conj]
  · classical
    let := finiteClasses (F := K)
    let := Fintype.ofFinite (Classes K)
    choose f hne hzero using separating_test μ
    intro v
    refine ⟨∑ a, (v a / orbital μ (rep a) (f a)) • f a, ?_⟩
    funext b
    dsimp only
    rw [map_sum, Finset.sum_eq_single b]
    · rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ (hne b)]
    · intro a _ hab
      rw [map_smul, hzero a b (Ne.symm hab), smul_zero]
    · simp

end Langlands.Endoscopy.SimultaneousTransfer.Inversion
