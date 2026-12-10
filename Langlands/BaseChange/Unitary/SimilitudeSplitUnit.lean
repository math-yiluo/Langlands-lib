import Langlands.BaseChange.Unitary.SimilitudeEtaleTopology
import Langlands.BaseChange.Unitary.SimilitudeSplitBorel

/-! # The spherical unit in split similitude coordinates -/

noncomputable section

set_option autoImplicit false

open MeasureTheory

namespace Langlands.BaseChange.Unitary

private theorem integralPair_map_iff {R S : Type*} [CommRing R] [CommRing S] {n : ℕ}
    (O : Subring R) (O' : Subring S) (f : R →+* S) (hf : ∀ x, f x ∈ O' ↔ x ∈ O)
    (g : GeneralLinear n R × Rˣ) :
    (Units.map f.mapMatrix.toMonoidHom g.1 ∈ GeneralLinearGroup.integralSubgroup (Fin n) O' ∧
      Units.map f.toMonoidHom g.2 ∈ O'.toSubmonoid.units) ↔
    (g.1 ∈ GeneralLinearGroup.integralSubgroup (Fin n) O ∧ g.2 ∈ O.toSubmonoid.units) := by
  simp only [GeneralLinearGroup.mem_integralSubgroup, Submonoid.mem_units_iff]
  change (((∀ i j, f (g.1 i j) ∈ O') ∧ (∀ i j, f (g.1⁻¹ i j) ∈ O')) ∧
    (f g.2.val ∈ O' ∧ f g.2.inv ∈ O')) ↔
    (((∀ i j, g.1 i j ∈ O) ∧ (∀ i j, g.1⁻¹ i j ∈ O)) ∧ (g.2.val ∈ O ∧ g.2.inv ∈ O))
  simp only [hf]

namespace UnramifiedSimilitudeDatum

variable {F : Type*} [Field F] [CharZero F] [TopologicalSpace F] [ValuativeRel F]
  [IsNonarchimedeanLocalField F] {n : ℕ} [NeZero n] (D : UnramifiedSimilitudeDatum F n)
  (P : D.base.SplitCoefficients)

include P

/-- In split coordinates the action preserves the upper hyperspecial subgroup. -/
theorem action_mem_K_iff (g : D.upper.G) :
    D.action g ∈ D.upper.K.subgroup ↔ g ∈ D.upper.K.subgroup := by
  let E := D.extension
  simp only [(D.upperSplitCoefficients P).mem_K_iff E.integralCoefficients E.hasCompactPowers_iff,
    D.splitGroupEquiv_action P]
  exact integralPair_map_iff E.integralCoefficients E.integralCoefficients D.generator.toRingHom
    (E.algEquiv_mem_integralCoefficients_iff D.generator) ((D.upperSplitCoefficients P).groupEquiv g)

/-- Scalar extension in split coordinates preserves and reflects hyperspecial membership. -/
theorem baseChange_mem_K_iff (g : D.base.G) :
    D.baseChange g ∈ D.upper.K.subgroup ↔ g ∈ D.base.K.subgroup := by
  let T := LocalFieldData.ofInstances F
  let E := D.extension
  rw [(D.upperSplitCoefficients P).mem_K_iff E.integralCoefficients E.hasCompactPowers_iff,
    P.mem_K_iff T.Integers (HasCompactPowers.iff_mem_integers T), D.splitGroupEquiv_baseChange P]
  exact integralPair_map_iff T.Integers E.integralCoefficients (algebraMap F E.L)
    E.algebraMap_mem_integralCoefficients_iff (P.groupEquiv g)

private theorem pow_action_mem_K (g : D.upper.G) (hg : g ∈ D.upper.K.subgroup) (d : ℕ) :
    (D.action ^ d) g ∈ D.upper.K.subgroup := by
  induction d with
  | zero => simpa only [pow_zero, MulAut.one_apply] using hg
  | succ d ih =>
    rw [pow_succ', MulAut.mul_apply]
    exact (D.action_mem_K_iff P _).mpr ih

private theorem orderedNorm_mem_K (g : D.upper.G) (hg : g ∈ D.upper.K.subgroup) (d : ℕ) :
    orderedNorm D.action d g ∈ D.upper.K.subgroup := by
  induction d with
  | zero => exact D.upper.K.subgroup.one_mem
  | succ d ih =>
    rw [orderedNorm_succ]
    exact D.upper.K.subgroup.mul_mem ih (D.pow_action_mem_K P g hg d)

/-- The torus norm maps the upper torus level into the base torus level. -/
theorem torusNorm_mem_torusLevel (t : D.upper.T) (ht : t ∈ D.upper.torusLevel.subgroup) :
    D.torusNorm t ∈ D.base.torusLevel.subgroup := by
  change (D.torusNorm t).val ∈ D.base.K.subgroup
  apply (D.baseChange_mem_K_iff P _).mp
  rw [D.baseChange_torusNorm]
  exact D.orderedNorm_mem_K P t.val ht D.degree

/-- Pullback of a base unramified character along the split torus norm. -/
def pullbackUnramifiedCharacter (P : D.base.SplitCoefficients) (χ : D.base.UnramifiedCharacter) :
    D.upper.UnramifiedCharacter :=
  ⟨χ.val.comp D.torusNorm, fun t ht => χ.property _ (D.torusNorm_mem_torusLevel P t ht)⟩

end UnramifiedSimilitudeDatum

namespace SimilitudeModel

attribute [local instance high] borelMeasurableSpace
attribute [local instance] borelSpace

variable {S : Type*} [CommRing S] [TopologicalSpace S] [IsTopologicalRing S] [T2Space S]
  {n : ℕ} [NeZero n] {C : SimilitudeModel S n}

/-- The modulus is one on the torus of the hyperspecial group. -/
theorem borelModulus_eq_one_of_mem_torusLevel (t : C.T) (ht : t ∈ C.torusLevel.subgroup) :
    C.borelModulus t = 1 := by
  let : LocallyCompactSpace C.N :=
    C.radicalLevel.isCompact.locallyCompactSpace_of_mem_nhds_of_group
      (C.radicalLevel.openSubgroup.isOpen.mem_nhds C.radicalLevel.subgroup.one_mem)
  let : C.radicalHaar.IsHaarMeasure := by unfold radicalHaar; infer_instance
  let : C.radicalHaar.Regular := by unfold radicalHaar; infer_instance
  let K := C.K.subgroup
  change t.val ∈ K at ht
  have hpre :
      (C.torusConj t) ⁻¹' (C.radicalLevel.subgroup : Set C.N) = C.radicalLevel.subgroup := by
    ext u
    change t.val * u.val * t.val⁻¹ ∈ K ↔ u.val ∈ K
    constructor
    · intro h
      have hu := K.mul_mem (K.mul_mem (K.inv_mem ht) h) ht
      have he : t.val⁻¹ * (t.val * u.val * t.val⁻¹) * t.val = u.val := by group
      rwa [he] at hu
    · intro hu
      exact K.mul_mem (K.mul_mem ht hu) (K.inv_mem ht)
  have h := mulEquivHaarChar_smul_preimage C.radicalHaar
    (X := (C.radicalLevel.subgroup : Set C.N)) (C.torusConj t)
  rw [hpre, C.radicalHaar_level] at h
  simpa [borelModulus, ENNReal.smul_def] using h

namespace SplitCoefficients

variable (P : C.SplitCoefficients)

omit [IsTopologicalRing S] [T2Space S] in
private theorem diagonal_mul_radical (t : C.T) (u : C.N) (i : Fin n) :
    (P.groupEquiv (t.val * u.val)).1 i i = (P.groupEquiv t.val).1 i i := by
  have ht := (P.mem_T_iff _).mp t.property
  have hu := ((GeneralLinear.mem_upperUnipotent_iff n S _).mp
    ((P.mem_N_iff _).mp u.property).1).2
  rw [map_mul]
  change ((P.groupEquiv t.val).1.val * (P.groupEquiv u.val).1.val) i i = _
  nth_rw 1 [← ht.diagonal_diag]
  rw [Matrix.diagonal_mul, hu i, mul_one]
  rfl

omit [IsTopologicalRing S] [T2Space S] in
private theorem radical_mul_diagonal (u : C.N) (t : C.T) (i : Fin n) :
    (P.groupEquiv (u.val * t.val)).1 i i = (P.groupEquiv t.val).1 i i := by
  have ht := (P.mem_T_iff _).mp t.property
  have hu := ((GeneralLinear.mem_upperUnipotent_iff n S _).mp
    ((P.mem_N_iff _).mp u.property).1).2
  rw [map_mul]
  change ((P.groupEquiv u.val).1.val * (P.groupEquiv t.val).1.val) i i = _
  nth_rw 1 [← ht.diagonal_diag]
  rw [Matrix.mul_diagonal, hu i, one_mul]
  rfl

include P

/-- A product of torus and radical elements belongs to the hyperspecial subgroup precisely
when both factors do. -/
theorem torus_mul_radical_mem_K_iff (O : Subring S)
    (hO : ∀ x : S, HasCompactPowers x ↔ x ∈ O) (t : C.T) (u : C.N) :
    t.val * u.val ∈ C.K.subgroup ↔
      t ∈ C.torusLevel.subgroup ∧ u ∈ C.radicalLevel.subgroup := by
  change t.val * u.val ∈ C.K.subgroup ↔ t.val ∈ C.K.subgroup ∧ u.val ∈ C.K.subgroup
  constructor
  · intro h
    have htu := (P.mem_K_iff O hO _).mp h
    have hlin := (GeneralLinearGroup.mem_integralSubgroup _ _ _).mp htu.1
    have hmul := ((P.mem_N_iff _).mp u.property).2
    have ht : t.val ∈ C.K.subgroup := by
      apply (P.mem_K_iff O hO _).mpr
      constructor
      · apply (GeneralLinearGroup.mem_integralSubgroup _ _ _).mpr
        have hdiag : Matrix.IsDiag (P.groupEquiv t.val).1.val := (P.mem_T_iff _).mp t.property
        have hdiagi : Matrix.IsDiag ((P.groupEquiv t.val).1⁻¹ : GeneralLinear n S).val := by
          simpa only [Subgroup.coe_inv, map_inv, Prod.fst_inv] using
            (P.mem_T_iff _).mp (t⁻¹ : C.T).property
        constructor
        · intro i j
          by_cases hij : i = j
          · subst j
            rw [← P.diagonal_mul_radical t u i]
            exact hlin.1 i i
          · rw [hdiag hij]
            exact O.zero_mem
        · intro i j
          by_cases hij : i = j
          · subst j
            have hi := P.radical_mul_diagonal (u⁻¹) (t⁻¹) i
            rw [Subgroup.coe_inv, Subgroup.coe_inv, ← mul_inv_rev, map_inv, map_inv,
              Prod.fst_inv, Prod.fst_inv] at hi
            rw [← hi]
            exact hlin.2 i i
          · rw [hdiagi hij]
            exact O.zero_mem
      · have hm := htu.2
        change C.multiplier (t.val * u.val) ∈ O.toSubmonoid.units at hm
        rw [map_mul, hmul, mul_one] at hm
        exact hm
    exact ⟨ht, by simpa only [← mul_assoc, inv_mul_cancel, one_mul] using
      C.K.subgroup.mul_mem (C.K.subgroup.inv_mem ht) h⟩
  · rintro ⟨ht, hu⟩
    exact C.K.subgroup.mul_mem ht hu

/-- The normalized Satake transform of the hyperspecial unit is one at every unramified
character. -/
theorem satakeTransform_sphericalUnit (O : Subring S)
    (hO : ∀ x : S, HasCompactPowers x ↔ x ∈ O) (χ : C.UnramifiedCharacter) :
    C.satakeTransform C.sphericalUnit χ.val = 1 := by
  classical
  let T : Set C.T := C.torusLevel.subgroup
  let U : Set C.N := C.radicalLevel.subgroup
  have hU : MeasurableSet U := C.radicalLevel.openSubgroup.isOpen.measurableSet
  have hT : MeasurableSet T := C.torusLevel.openSubgroup.isOpen.measurableSet
  have hu (t : C.T) (ht : t ∈ T) :
      (∫ u : C.N, C.sphericalUnit (t.val * u.val) ∂C.radicalHaar) = 1 := by
    calc
      _ = ∫ u : C.N, U.indicator (fun _ => (1 : ℂ)) u ∂C.radicalHaar := by
        apply integral_congr_ae
        filter_upwards with u
        simp only [sphericalUnit, Hecke.TestFunction.subgroupIndicator_apply, Set.indicator_apply]
        change (if t.val * u.val ∈ C.K.subgroup then (1 : ℂ) else 0) = _
        rw [P.torus_mul_radical_mem_K_iff O hO,
          and_iff_right (show t ∈ C.torusLevel.subgroup from ht)]
        rfl
      _ = 1 := by
        rw [integral_indicator_const 1 hU]
        change (C.radicalHaar (C.radicalLevel.subgroup : Set C.N)).toReal • (1 : ℂ) = 1
        rw [C.radicalHaar_level]
        simp
  have hf (t : C.T) (ht : t ∉ T) :
      (∫ u : C.N, C.sphericalUnit (t.val * u.val) ∂C.radicalHaar) = 0 := by
    calc
      _ = ∫ _ : C.N, (0 : ℂ) ∂C.radicalHaar := by
        apply integral_congr_ae
        filter_upwards with u
        simp only [sphericalUnit, Hecke.TestFunction.subgroupIndicator_apply, Set.indicator_apply]
        change (if t.val * u.val ∈ C.K.subgroup then (1 : ℂ) else 0) = _
        rw [P.torus_mul_radical_mem_K_iff O hO]
        exact ite_eq_right (fun h => ht h.1)
      _ = 0 := integral_zero _ _
  unfold satakeTransform
  calc
    _ = ∫ t : C.T, T.indicator (fun _ => (1 : ℂ)) t ∂C.torusHaar := by
      apply integral_congr_ae
      filter_upwards with t
      by_cases ht : t ∈ T
      · rw [hu t ht, χ.property t ht, C.borelModulus_eq_one_of_mem_torusLevel t ht,
          Set.indicator_of_mem ht]
        simp
      · rw [hf t ht, Set.indicator_of_notMem ht, zero_mul, zero_mul]
    _ = 1 := by
      rw [integral_indicator_const 1 hT]
      change (C.torusHaar (C.torusLevel.subgroup : Set C.T)).toReal • (1 : ℂ) = 1
      rw [C.torusHaar_level]
      simp

end SplitCoefficients

end SimilitudeModel

namespace UnramifiedSimilitudeDatum

variable {F : Type*} [Field F] [CharZero F] [TopologicalSpace F] [ValuativeRel F]
  [IsNonarchimedeanLocalField F] {n : ℕ} [NeZero n] (D : UnramifiedSimilitudeDatum F n)

/-- The spherical units form a Satake norm pair in the split case. -/
theorem isUnitNormPair_of_split (P : D.base.SplitCoefficients) : IsUnitNormPair D := by
  let T := LocalFieldData.ofInstances F
  let E := D.extension
  refine ⟨D.base.sphericalUnit_mem, D.upper.sphericalUnit_mem, fun χ => ?_⟩
  change D.base.satakeTransform D.base.sphericalUnit χ.val =
    D.upper.satakeTransform D.upper.sphericalUnit (D.pullbackUnramifiedCharacter P χ).val
  rw [P.satakeTransform_sphericalUnit T.Integers (HasCompactPowers.iff_mem_integers T),
    (D.upperSplitCoefficients P).satakeTransform_sphericalUnit E.integralCoefficients
      E.hasCompactPowers_iff]

end UnramifiedSimilitudeDatum

end Langlands.BaseChange.Unitary
