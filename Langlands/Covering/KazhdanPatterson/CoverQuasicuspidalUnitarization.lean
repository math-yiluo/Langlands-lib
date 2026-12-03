import Langlands.AllField.LocalField.SmoothCharacterNormProof
import Langlands.Covering.KazhdanPatterson.CoverQuasicuspidalCoefficients
import Langlands.Covering.KazhdanPatterson.CoveredLeviDeterminantUnitStructure
import Langlands.Covering.KazhdanPatterson.LocalSplitSigmaCompact
import Langlands.Representation.Category.CentralCharacterRegularity
import Langlands.Representation.CompactCoefficient.RestrictedSplitting
import Langlands.Representation.Unitary.CentralUnitarizer
import Langlands.Representation.Unitary.LeviCuspidalRealUnitarizationProof

/-! # Real unitarization and admissibility on the full cover -/

noncomputable section

namespace Langlands.KazhdanPatterson

open GeneralLinear (determinant scalar)
open Multiplicative (ofAdd toAdd)
open NormalizedTwoCocycle.Extension (inl projection projection_inl projection_surjective)
open MeasureTheory
open scoped commutatorElement NNReal

attribute [local instance] trivialCoefficientAction

universe u v

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {r n : ℕ}
  (σ : CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F))
  (D : LocalSplitData (projection σ)) (hn : (n : F) ≠ 0)

private theorem residueNormalizedAbsoluteValue_apply_unit (a : Fˣ) :
    LocalField.residueNormalizedAbsoluteValue F a = (LocalFieldData.ofInstances F).normalizedAbs a := by
  let T := LocalFieldData.ofInstances F
  have ho : FML.ord F (a : F) = (T.ord a : WithTop ℤ) := FML.ord_of_ne_zero F a.ne_zero
  change LocalField.residueNormalizedAbsoluteValue F a = T.normalizedAbs a
  rw [T.normalizedAbs_of_ne_zero a.ne_zero]
  exact LocalField.residueNormalizedAbsoluteValue_of_ord_eq F ho

private theorem kpDeterminantOrder_eq_one_iff (g : σ.Extension) :
    kpDeterminantOrder σ g = 1 ↔
      (LocalFieldData.ofInstances F).normalizedAbs (determinant (projection σ g) : F) = 1 :=
  (LocalFieldData.ofInstances F).ord_eq_zero_iff_normalizedAbs _

private theorem isOpen_kpDeterminantOrder_ker :
    letI := D.topology
    IsOpen ((kpDeterminantOrder σ).ker : Set σ.Extension) := by
  let := D.topology
  have he : ((kpDeterminantOrder σ).ker : Set σ.Extension) =
      projection σ ⁻¹' (JacquetLanglands.determinantNorm F r).ker := by
    ext g
    change kpDeterminantOrder σ g = 1 ↔ JacquetLanglands.determinantNorm F r (projection σ g) = 1
    rw [kpDeterminantOrder_eq_one_iff, ← Units.val_inj, ← NNReal.coe_inj]
    change (LocalFieldData.ofInstances F).normalizedAbs (determinant (projection σ g) : F) = 1 ↔
      LocalField.residueNormalizedAbsoluteValue F (determinant (projection σ g) : F) = 1
    rw [residueNormalizedAbsoluteValue_apply_unit]
  rw [he]
  exact (JacquetLanglands.isOpen_determinantNorm_ker F r).preimage D.continuous_projection

omit D hn in
/-- The `n`-th power of a lift of the uniformizer scalar is central with order `r * n`. -/
theorem exists_center_kpDeterminantOrder_eq :
    ∃ z : Subgroup.center σ.Extension, kpDeterminantOrder σ z = ofAdd (r * n : ℤ) := by
  let T := LocalFieldData.ofInstances F
  obtain ⟨x, hx⟩ := projection_surjective σ (scalar (n := r) T.uniformizerUnit)
  have hz : x ^ n ∈ Subgroup.center σ.Extension := by
    rw [Subgroup.mem_center_iff]
    intro y
    have hc : projection σ ⁅x, y⁆ = 1 := by
      rw [map_commutatorElement, hx, commutatorElement_eq_one_iff_commute]
      exact Matrix.GeneralLinearGroup.scalar_commute _ _
    exact (pow_mul_eq_mul_pow_of_commutator_mem_center n (σ.ker_projection_le_center hc)
      (σ.ker_projection_pow n (fun a => Subtype.ext a.property) _ hc)).symm
  refine ⟨⟨x ^ n, hz⟩, toAdd.injective ?_⟩
  have ho : (kpDeterminantOrder σ x).toAdd = (r : ℤ) := by
    change T.ord (determinant (projection σ x) : F) = _
    rw [hx, ← zpow_one T.uniformizerUnit, ord_determinant_scalar_uniformizer_zpow T, mul_one]
  change (kpDeterminantOrder σ (x ^ n)).toAdd = (r : ℤ) * n
  rw [map_pow, toAdd_pow, ho, nsmul_eq_mul, mul_comm]

include hn in
private theorem kpDeterminantOrder_ker_sup_center_finiteIndex (hr : 0 < r) :
    ((kpDeterminantOrder σ).ker ⊔ Subgroup.center σ.Extension).FiniteIndex := by
  let m := r * n
  have hn' : n ≠ 0 := by rintro rfl; exact hn Nat.cast_zero
  let : NeZero m := ⟨Nat.mul_ne_zero hr.ne' hn'⟩
  let q := kpDeterminantOrder σ
  obtain ⟨z, hz⟩ := exists_center_kpDeterminantOrder_eq σ
  let φ := (AddMonoidHom.toMultiplicative (Int.castAddHom (ZMod m))).comp q
  apply Subgroup.finiteIndex_of_le (H := φ.ker)
  intro x hx
  have hxzero : ((q x).toAdd : ZMod m) = 0 := congrArg toAdd (MonoidHom.mem_ker.mp hx)
  obtain ⟨k, hk⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hxzero
  have hzq : q z = ofAdd (r * n : ℤ) := hz
  have hy : x * (z : σ.Extension) ^ (-k) ∈ q.ker := by
    apply MonoidHom.mem_ker.mpr
    apply toAdd.injective
    change (q (x * (z : σ.Extension) ^ (-k))).toAdd = 0
    rw [map_mul, map_zpow, toAdd_mul, toAdd_zpow, hk, hzq, zsmul_eq_mul]
    change ((r : ℤ) * (n : ℤ)) * k + (-k) * ((r : ℤ) * (n : ℤ)) = 0
    ring
  have hz' := Subgroup.zpow_mem (Subgroup.center σ.Extension) z.property k
  have h := Subgroup.mul_mem_sup hy hz'
  rwa [mul_assoc, ← zpow_add, neg_add_cancel, zpow_zero, mul_one] at h

include hn in
private theorem isCompact_kpDeterminantOrder_center_ker (hr : 0 < r) :
    letI := D.topology
    IsCompact (((kpDeterminantOrder σ).comp (Subgroup.center σ.Extension).subtype).ker :
      Set (Subgroup.center σ.Extension)) := by
  let := D.topology
  let := D.isTopologicalGroup
  let T := LocalFieldData.ofInstances F
  let : T2Space (GeneralLinear r F) := LocalFieldTopology.generalLinear_t2Space F r
  let : T2Space σ.Extension := D.t2Space
  let S : Set Fˣ := {a | T.normalizedAbs (a : F) = 1}
  have hS : IsCompact S := T.isCompact_normalizedAbs_eq_one_units
  let Z := Subgroup.center σ.Extension
  have hZ : IsClosed (Z : Set σ.Extension) := by
    simpa only [Z, Set.centralizer_univ, Subgroup.coe_center] using
      (Set.isClosed_centralizer (Set.univ : Set σ.Extension))
  let C := (projection σ) ⁻¹' (scalar (n := r) '' S)
  have hC : IsCompact C := (isProperMap_projection σ D hn).isCompact_preimage
    (hS.image (GeneralLinear.scalarContinuous (n := r)).continuous)
  have hscalar (a : Fˣ) : T.ordUnits (determinant (scalar (n := r) a)) = 1 ↔ a ∈ S := by
    have hd : determinant (scalar (n := r) a) = a ^ r := by
      change Matrix.GeneralLinearGroup.det (Matrix.GeneralLinearGroup.scalar (Fin r) a) = _
      rw [Matrix.GeneralLinearGroup.det_scalar, Fintype.card_fin]
    rw [hd, map_pow, ← toAdd.injective.eq_iff, toAdd_pow, nsmul_eq_mul, toAdd_one, mul_eq_zero]
    have hr' : (r : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr hr.ne'
    rw [or_iff_right hr', T.ordUnits_apply]
    exact T.ord_eq_zero_iff_normalizedAbs a
  suffices he : (((kpDeterminantOrder σ).comp Z.subtype).ker : Set Z) = Subtype.val ⁻¹' C by
    rw [he]
    exact hZ.isClosedEmbedding_subtypeVal.isCompact_preimage hC
  ext z
  change kpDeterminantOrder σ z = 1 ↔ projection σ z ∈ scalar (n := r) '' S
  have hp : projection σ z ∈ Subgroup.center (GeneralLinear r F) := by
    rw [Subgroup.mem_center_iff]
    intro h
    obtain ⟨y, rfl⟩ := projection_surjective σ h
    simpa only [map_mul] using congrArg (projection σ) ((Subgroup.mem_center_iff.mp z.property) y)
  rw [Matrix.GeneralLinearGroup.center_eq_range_scalar] at hp
  constructor
  · intro hz
    obtain ⟨a, ha⟩ := hp
    refine ⟨a, (hscalar a).mp ?_, ha⟩
    rw [ha]
    exact hz
  · rintro ⟨a, ha, he⟩
    change T.ordUnits (determinant (projection σ z)) = 1
    rw [← he]
    exact (hscalar a).mpr ha

/-- The exponent that makes the scalar action of `z` have modulus one, provided the
normalized absolute value of its projected determinant differs from one. -/
def kpCentralUnitarizingExponent (χ : Subgroup.center σ.Extension →* ℂˣ)
    (z : Subgroup.center σ.Extension) : ℝ :=
  Real.log (‖(χ z : ℂ)‖⁻¹) /
    Real.log ((LocalFieldData.ofInstances F).normalizedAbs (determinant (projection σ z) : F))

include hn in
private theorem unitaryCentralCharacter_kpRealPowerTwist
    (hr : 0 < r) (ε : FaithfulCoefficientCharacter (rootsOfUnity n F)) :
    letI := D.topology
    ∀ A : GenuineSmoothRep.{u, u, v} (inl σ) ε,
      A.obj.IsIrreducible →
      ∃ s : ℝ, Nonempty (UnitaryCentralCharacter
        (((kpRealPowerTwist (inl σ) (projection σ)
          D.continuous_projection (projection_inl σ) ε s).obj A).obj.representation)) := by
  let := D.topology
  let := D.isTopologicalGroup
  intro A hA
  have : Finite (rootsOfUnity n F) := by
    let : NeZero n := ⟨by rintro rfl; exact hn Nat.cast_zero⟩
    infer_instance
  obtain ⟨χ, hχ⟩ := exists_centralCharacter_of_irreducible_localCover σ D A.obj hA
  obtain ⟨z, hz⟩ := exists_center_kpDeterminantOrder_eq σ
  let s := kpCentralUnitarizingExponent σ χ z
  refine ⟨s, ?_⟩
  let p := kpRealPowerCharacter (projection σ) s
  let χs := (p.comp (Subgroup.center σ.Extension).subtype) * χ
  let ρ := ((kpRealPowerTwist (inl σ) (projection σ)
    D.continuous_projection (projection_inl σ) ε s).obj A).obj
  have hρ : ρ.HasCentralCharacter χs := by
    intro t v
    let v₀ : A.obj := v
    change (p t : ℂ) • A.obj.representation t v₀ = ((p t * χ t : ℂˣ) : ℂ) • v₀
    rw [hχ t v₀, smul_smul, Units.val_mul]
  let : A.obj.representation.IsIrreducible := hA
  have : Nontrivial ρ := IsSimpleModule.nontrivial (MonoidAlgebra ℂ σ.Extension) A.obj.representation.asModule
  have hχs : IsOpen (χs.ker : Set (Subgroup.center σ.Extension)) := hρ.isOpen_ker ρ
  refine ⟨{ character := χs, isOpen_ker := hχs, acts := hρ, norm_eq_one := ?_ }⟩
  let ν := PositiveCharacter.normCharacter χs
  have hν (t : Subgroup.center σ.Extension)
      (ht : kpDeterminantOrder σ t = 1) : ν t = 1 := by
    let S := ((kpDeterminantOrder σ).comp (Subgroup.center σ.Extension).subtype).ker
    exact PositiveCharacter.eq_one_on_compact ν
      (PositiveCharacter.isOpen_ker_normCharacter χs hχs) S
      (isCompact_kpDeterminantOrder_center_ker σ D hn hr) ⟨t, ht⟩
  have hm : r * n ≠ 0 := Nat.mul_ne_zero hr.ne' (by rintro rfl; exact hn Nat.cast_zero)
  have hz1 : kpDeterminantOrder σ z ≠ 1 := by
    rw [hz]
    change (r : ℤ) * (n : ℤ) ≠ 0
    exact_mod_cast hm
  have hzν : ν z = 1 := by
    apply Units.ext
    apply NNReal.coe_injective
    change ‖((kpRealPowerCharacter (projection σ) s z * χ z : ℂˣ) : ℂ)‖ = 1
    let T := LocalFieldData.ofInstances F
    let a := T.normalizedAbs (determinant (projection σ z) : F)
    have ha : 0 < a := T.normalizedAbs_pos (determinant (projection σ z)).ne_zero
    have ha1 : a ≠ 1 := fun h => hz1 ((kpDeterminantOrder_eq_one_iff σ z).mpr h)
    have hlog : Real.log a ≠ 0 := by
      intro he
      have := Real.exp_log ha
      rw [he, Real.exp_zero] at this
      exact ha1 this.symm
    have hχpos : 0 < ‖(χ z : ℂ)‖ := norm_pos_iff.mpr (χ z).ne_zero
    rw [Units.val_mul, norm_mul, coe_kpRealPowerCharacter, residueNormalizedAbsoluteValue_apply_unit,
      Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg ha.le s)]
    change a ^ s * ‖(χ z : ℂ)‖ = 1
    rw [Real.rpow_def_of_pos ha]
    change Real.exp (Real.log a * (Real.log (‖(χ z : ℂ)‖⁻¹) / Real.log a)) * ‖(χ z : ℂ)‖ = 1
    rw [mul_comm (Real.log a), div_mul_cancel₀ _ hlog, Real.exp_log (inv_pos.mpr hχpos),
      inv_mul_cancel₀ hχpos.ne']
  intro t
  let k := (kpDeterminantOrder σ t).toAdd
  have ht : kpDeterminantOrder σ ((t ^ (r * n) * z ^ (-k) : Subgroup.center σ.Extension) :
      σ.Extension) = 1 := by
    apply toAdd.injective
    change (kpDeterminantOrder σ ((t : σ.Extension) ^ (r * n) * (z : σ.Extension) ^ (-k))).toAdd = 0
    rw [map_mul, map_pow, map_zpow, toAdd_mul, toAdd_pow, toAdd_zpow, hz, nsmul_eq_mul,
      zsmul_eq_mul]
    simp only [Nat.cast_mul, toAdd_ofAdd]
    change (r : ℤ) * (n : ℤ) * k + (-k) * ((r : ℤ) * (n : ℤ)) = 0
    ring
  have hpow := hν (t ^ (r * n) * z ^ (-k)) ht
  rw [map_mul, map_pow, map_zpow, hzν, one_zpow, mul_one] at hpow
  exact congrArg (fun x : ℝ≥0ˣ => (x.val : ℝ)) (nnrealUnits_eq_one_of_pow_eq_one hm hpow)

include hn in
/-- An irreducible quasicuspidal smooth representation on the full cover is admissible. -/
theorem isAdmissible_of_isKPQuasicuspidal_via_compactCoefficients (hr : 0 < r) :
    letI := D.topology
    ∀ A : SmoothRep.{0, u, v} ℂ σ.Extension,
      A.IsIrreducible → IsKPQuasicuspidal σ D hn A.representation → A.IsAdmissible := by
  let := D.topology
  let := D.isTopologicalGroup
  let : T2Space (GeneralLinear r F) := LocalFieldTopology.generalLinear_t2Space F r
  let : LocallyCompactSpace (GeneralLinear r F) := LocalFieldTopology.generalLinear_locallyCompactSpace F r
  let : NonarchimedeanGroup (GeneralLinear r F) := LocalFieldTopology.generalLinear_nonarchimedean F r
  let : T2Space σ.Extension := D.t2Space
  let : LocallyCompactSpace σ.Extension := D.locallyCompactSpace
  let : NonarchimedeanGroup σ.Extension := D.nonarchimedeanGroup
  let : Finite (rootsOfUnity n F) := by
    let : NeZero n := ⟨by rintro rfl; exact hn Nat.cast_zero⟩
    infer_instance
  intro A hA hQ
  obtain ⟨χ, hχ⟩ := exists_centralCharacter_of_irreducible_localCover σ D A hA
  let H : OpenSubgroup σ.Extension := ⟨(kpDeterminantOrder σ).ker, isOpen_kpDeterminantOrder_ker σ D⟩
  let : H.toSubgroup.Normal := inferInstanceAs ((kpDeterminantOrder σ).ker.Normal)
  let : (H.toSubgroup ⊔ Subgroup.center σ.Extension).FiniteIndex :=
    kpDeterminantOrder_ker_sup_center_finiteIndex σ hn hr
  obtain ⟨m, W, hW, hind, htop⟩ := RestrictedSplitting.exists_independent_irreducible
    A.representation H.toSubgroup hA (fun z => ⟨(χ z : ℂ), hχ z⟩)
  let : IsTopologicalGroup H := inferInstanceAs (IsTopologicalGroup H.toSubgroup)
  let : LocallyCompactSpace H := H.isOpen.locallyCompactSpace
  let : MeasurableSpace H := borel H
  let : BorelSpace H := ⟨rfl⟩
  let A₀ := SmoothRep.restrictSubgroup H.toSubgroup A
  have hc : HasCompactSmoothDualCoefficients A₀.representation :=
    hasCompactSmoothDualCoefficients_kpDeterminantOrder_ker σ D hn hr A hQ
  have ha (i : Fin m) : IsAdmissible (W i).toRepresentation := by
    have hs := CompactSplitting.isSmooth_subrepresentation A₀.isSmooth (W i)
    have hcofinal := RestrictedSplitting.compact_cofinal H
    exact CompactSplitting.isAdmissible_of_compactCoefficients (Measure.haar : Measure H)
      hcofinal _ hs (hW i) (hasCompactSmoothDualCoefficients_subrepresentation hcofinal A₀ hc (W i))
  refine ⟨A.isSmooth, fun K => ?_⟩
  let K₀ := K.comap H.toSubgroup.subtype continuous_subtype_val
  let P (i : Fin m) :
      fixedVectors A.representation K.toSubgroup →ₗ[ℂ]
        fixedVectors (W i).toRepresentation K₀.toSubgroup :=
    ((RestrictedSplitting.proj W hind htop i).comp
      (fixedVectors A.representation K.toSubgroup).subtype).codRestrict _ (fun x => by
        intro k
        have hx := x.property (⟨k.val.val, k.property⟩ : K)
        change (W i).toRepresentation k.val (RestrictedSplitting.proj W hind htop i x.val) =
          RestrictedSplitting.proj W hind htop i x.val
        rw [← RestrictedSplitting.proj_apply]
        exact congrArg (RestrictedSplitting.proj W hind htop i) hx)
  let f := LinearMap.pi P
  let : ∀ i : Fin m, FiniteDimensional ℂ
      (fixedVectors (W i).toRepresentation K₀.toSubgroup) := fun i => (ha i).2 K₀
  refine FiniteDimensional.of_injective f (fun x y hxy => Subtype.ext ?_)
  rw [← RestrictedSplitting.sum_proj W hind htop x.val,
    ← RestrictedSplitting.sum_proj W hind htop y.val]
  exact Finset.sum_congr rfl fun i _ =>
    congrArg (fun z : fixedVectors (W i).toRepresentation K₀.toSubgroup =>
      (z.val : A)) (congrFun hxy i)

include hn in
/-- A real twist of an irreducible quasicuspidal genuine representation of the full cover
has an invariant positive form. -/
theorem exists_isUnitarizable_kpRealPowerTwist_of_isKPQuasicuspidal
    (hr : 0 < r) (ε : FaithfulCoefficientCharacter (rootsOfUnity n F)) :
    letI := D.topology
    ∀ A : GenuineSmoothRep.{u, u, v} (inl σ) ε,
      A.obj.IsIrreducible → IsKPQuasicuspidal σ D hn A.obj.representation →
      ∃ s : ℝ, IsUnitarizable (((kpRealPowerTwist (inl σ) (projection σ)
        D.continuous_projection (projection_inl σ) ε s).obj A).obj.representation) := by
  let := D.topology
  let := D.isTopologicalGroup
  let : T2Space (GeneralLinear r F) := LocalFieldTopology.generalLinear_t2Space F r
  let : LocallyCompactSpace (GeneralLinear r F) := LocalFieldTopology.generalLinear_locallyCompactSpace F r
  let : NonarchimedeanGroup (GeneralLinear r F) := LocalFieldTopology.generalLinear_nonarchimedean F r
  let : T2Space σ.Extension := D.t2Space
  let : LocallyCompactSpace σ.Extension := D.locallyCompactSpace
  let : NonarchimedeanGroup σ.Extension := D.nonarchimedeanGroup
  intro A hirr hQ
  obtain ⟨s, ⟨c⟩⟩ := unitaryCentralCharacter_kpRealPowerTwist σ D hn hr ε A hirr
  refine ⟨s, ?_⟩
  let W := ((kpRealPowerTwist (inl σ) (projection σ)
    D.continuous_projection (projection_inl σ) ε s).obj A).obj
  have hWi : W.IsIrreducible :=
    (isIrreducible_twist_iff (kpRealPowerCharacter (projection σ) s) A.obj.representation).mpr hirr
  have hcofinal (K : OpenSubgroup σ.Extension) :
      ∃ L : OpenSubgroup σ.Extension, IsCompact (L : Set σ.Extension) ∧ L ≤ K := by
    obtain ⟨L, hL, hLK⟩ := compactOpenSubgroupBasis σ.Extension
      (K : Set σ.Extension) K.mem_nhds_one
    exact ⟨L, hL, fun _ hx => hLK hx⟩
  obtain ⟨ℓ, hℓ⟩ := exists_nonzero_smoothDual_of_irreducible_compact_cofinal hcofinal
    A.obj.representation A.obj.isSmooth hirr
  let H := (kpDeterminantOrder σ).ker
  let : (H ⊔ Subgroup.center σ.Extension).FiniteIndex :=
    kpDeterminantOrder_ker_sup_center_finiteIndex σ hn hr
  have hℓH : IsSmoothVector (Representation.dual (A.obj.representation.comp H.subtype)) ℓ.val := by
    rw [dual_comp_monoidHom]
    exact isSmoothVector_comp H.subtype continuous_subtype_val ℓ.property
  have he : W.representation.comp H.subtype = A.obj.representation.comp H.subtype := by
    ext x v
    change (kpRealPowerCharacter (projection σ) s x.val : ℂ) • A.obj.representation x.val v =
      A.obj.representation x.val v
    rw [coe_kpRealPowerCharacter, residueNormalizedAbsoluteValue_apply_unit]
    have hx := (kpDeterminantOrder_eq_one_iff σ x.val).mp x.property
    change (((LocalFieldData.ofInstances F).normalizedAbs
      (determinant (projection σ x.val) : F) ^ s : ℝ) : ℂ) • A.obj.representation x.val v = _
    rw [hx, Real.one_rpow, Complex.ofReal_one, one_smul]
  have hH (v : W) : HasCompactSupport (matrixCoefficient (W.representation.comp H.subtype) ℓ.val v) := by
    rw [he]
    exact hasCompactSmoothDualCoefficients_kpDeterminantOrder_ker σ D hn hr A.obj hQ v ℓ.val hℓH
  have : IsClosed (Subgroup.center σ.Extension : Set σ.Extension) := by
    simpa only [Set.centralizer_univ, Subgroup.coe_center] using
      (Set.isClosed_centralizer (Set.univ : Set σ.Extension))
  let Q := σ.Extension ⧸ Subgroup.center σ.Extension
  let : MeasurableSpace Q := borel Q
  let : BorelSpace Q := ⟨rfl⟩
  let μ : Measure Q := (Measure.haar : Measure Q).inv
  have hL2 (v : W) : MemLp (c.coefficientNorm ℓ.val v) 2 μ :=
    (c.continuous_coefficientNorm ℓ.val v (W.isSmooth v)).memLp_of_hasCompactSupport
      (c.hasCompactSupport_coefficientNorm_of_finiteIndex H ℓ.val hH v)
  exact ⟨c.coefficientProductForm W.isSmooth hWi ℓ.val hℓ μ hL2⟩

end Langlands.KazhdanPatterson
