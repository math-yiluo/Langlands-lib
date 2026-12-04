import Langlands.Covering.KazhdanPatterson.CoverHarishChandraForwardProof
import Langlands.Covering.KazhdanPatterson.MetaplecticTensorProductRealTwist
import Langlands.Representation.Unitary.CentralUnitarizer
import Langlands.Representation.Aubert.General.RationalCompactRestrictionUnitarity
import Langlands.Representation.CompactCoefficient.CentralCharacterQuotient
import Langlands.Representation.Twist.PullbackProof
import Langlands.Representation.Smooth.RenardCentralCharacterProof
import Langlands.BaseChange.CentralQuotientWindowMeasure

/-! # Real determinant twists on a covered Levi -/

noncomputable section

namespace Langlands.KazhdanPatterson

open GeneralLinear (BlockShape determinant)
open NormalizedTwoCocycle.Extension (projection)
open scoped NNReal

attribute [local instance] trivialCoefficientAction

universe u v

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {r n : ℕ}
  (σ : CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F))
  (D : LocalSplitData (projection σ)) (hn : (n : F) ≠ 0)
  (K : Finset (Fin (r - 1)))

local notation "B" => kpRootShape r K
local notation "M" => leviPreimage B σ
local notation "T" => LocalFieldData.ofInstances F

/-- The tuple of block determinant orders on the covered Levi. -/
def kpLeviDeterminantOrder : M →* (Fin (B).length → Multiplicative ℤ) :=
  (MonoidHom.pi fun i => (T).ordUnits.comp
    (determinant.comp (Pi.evalMonoidHom _ i))).comp (coveredLeviBlockProjection B σ)

@[simp] theorem toAdd_kpLeviDeterminantOrder (x : M) (i : Fin (B).length) :
    (kpLeviDeterminantOrder σ K x i).toAdd =
      (T).ord (determinant (coveredLeviBlockProjection B σ x i) : F) := rfl

private theorem kpLeviDeterminantOrder_surjective :
    Function.Surjective (kpLeviDeterminantOrder σ K) := by
  intro k
  have h (i : Fin (B).length) : ∃ g : GeneralLinear ((B).size i) F,
      determinant g = (T).uniformizerUnit ^ (k i).toAdd := by
    have : Nonempty (Fin ((B).size i)) := ⟨⟨0, (B).positive i⟩⟩
    exact Matrix.GeneralLinearGroup.det_surjective _
  choose a ha using h
  obtain ⟨x, hx⟩ := coveredLeviBlockProjection_surjective σ B a
  refine ⟨x, funext fun i => ?_⟩
  apply Multiplicative.toAdd.injective
  rw [toAdd_kpLeviDeterminantOrder, hx, ha i, Units.val_zpow_eq_zpow_val,
    (T).uniformizerUnit_val, (T).ord_zpow, (T).ord_uniformizer, mul_one]

@[simp] theorem ker_kpLeviDeterminantOrder :
    (kpLeviDeterminantOrder σ K).ker = kpLeviDeterminantUnit σ K := by
  ext x
  rw [MonoidHom.mem_ker]
  change _ ↔ coveredLeviBlockProjection B σ x ∈
    AllField.CuspidalSupport.determinantUnitSubgroup T B
  rw [AllField.CuspidalSupport.mem_determinantUnitSubgroup_iff_normalizedAbs]
  constructor
  · intro hx i
    apply ((T).ord_eq_zero_iff_normalizedAbs _).mp
    exact congrArg Multiplicative.toAdd (congrFun hx i)
  · intro hx
    funext i
    apply Multiplicative.toAdd.injective
    exact ((T).ord_eq_zero_iff_normalizedAbs _).mpr (hx i)

include hn in
private theorem finiteIndex_range_center_determinantOrder :
    ((kpLeviDeterminantOrder σ K).comp (Subgroup.center M).subtype).range.FiniteIndex := by
  let q := kpLeviDeterminantOrder σ K
  have : (q.ker ⊔ Subgroup.center M).FiniteIndex := by
    change ((kpLeviDeterminantOrder σ K).ker ⊔ Subgroup.center M).FiniteIndex
    rw [ker_kpLeviDeterminantOrder]
    exact kpLeviDeterminantUnit_sup_center_finiteIndex σ hn K
  have h := Subgroup.FiniteIndex.map_of_surjective
    (H := q.ker ⊔ Subgroup.center M) (f := q)
    (kpLeviDeterminantOrder_surjective σ K)
  rw [Subgroup.map_sup, Subgroup.map_ker_self, bot_sup_eq] at h
  rw [MonoidHom.range_comp, Subgroup.range_subtype]
  exact h

include hn in
private theorem isCompact_ker_center_determinantOrder :
    let _ : TopologicalSpace σ.Extension := D.topology
    IsCompact (((kpLeviDeterminantOrder σ K).comp (Subgroup.center M).subtype).ker :
      Set (Subgroup.center M)) := by
  let _ : TopologicalSpace σ.Extension := D.topology
  let _ : IsTopologicalGroup σ.Extension := D.isTopologicalGroup
  let _ : T2Space (GeneralLinear r F) := LocalFieldTopology.generalLinear_t2Space F r
  let _ : T2Space σ.Extension := D.t2Space
  let C := ((B).blockScalarLevi F) '' (Set.univ.pi fun _ : Fin (B).length => (FML.unitGroup F : Set Fˣ))
  have hC : IsCompact C :=
    (isCompact_univ_pi fun _ => BaseChange.isCompact_unitGroup F).image
      (continuous_pi fun i => (GeneralLinear.scalarContinuous (n := (B).size i)).continuous.comp
        (continuous_apply i))
  have hpre := isCompact_preimage_coveredLeviBlockProjection σ D hn K hC
  have hZ : IsClosed (Subgroup.center M : Set M) := by
    rw [← Subgroup.centralizer_univ]
    exact Set.isClosed_centralizer _
  have hpreZ := hZ.isClosedEmbedding_subtypeVal.isCompact_preimage hpre
  have hopen : IsOpen (((kpLeviDeterminantOrder σ K).comp (Subgroup.center M).subtype).ker :
      Set (Subgroup.center M)) := by
    change IsOpen (Subtype.val ⁻¹' ((kpLeviDeterminantOrder σ K).ker : Set M))
    rw [ker_kpLeviDeterminantOrder]
    exact (isOpen_kpLeviDeterminantUnit σ D K).preimage continuous_subtype_val
  have hkerClosed := ((kpLeviDeterminantOrder σ K).comp (Subgroup.center M).subtype).ker
    |>.isClosed_of_isOpen hopen
  refine hpreZ.of_isClosed_subset hkerClosed ?_
  intro z hz
  have hp : coveredLeviBlockProjection B σ (z : M) ∈ Subgroup.center ((B).Levi F) := by
    rw [Subgroup.mem_center_iff]
    intro b
    obtain ⟨x, rfl⟩ := coveredLeviBlockProjection_surjective σ B b
    rw [← map_mul, ← map_mul, Subgroup.mem_center_iff.mp z.property x]
  rw [Subgroup.center_pi, Subgroup.mem_pi] at hp
  have h (i : Fin (B).length) : ∃ a : Fˣ,
      GeneralLinear.scalar a = coveredLeviBlockProjection B σ (z : M) i := by
    have h := hp i (Set.mem_univ _)
    rwa [Matrix.GeneralLinearGroup.center_eq_range_scalar] at h
  choose a ha using h
  refine ⟨a, Set.mem_pi.mpr fun i _ => ?_, funext ha⟩
  change a i ∈ FML.unitGroup F
  rw [FML.mem_unitGroup_iff_ord_eq_zero, FML.ord_of_ne_zero F (a i).ne_zero]
  have hk : (T).ord (determinant (coveredLeviBlockProjection B σ (z : M) i) : F) = 0 :=
    congrArg Multiplicative.toAdd (congrFun (MonoidHom.mem_ker.mp hz) i)
  rw [← ha i] at hk
  change (T).ord (Matrix.GeneralLinearGroup.det
    (Matrix.GeneralLinearGroup.scalar (Fin ((B).size i)) (a i)) : F) = 0 at hk
  rw [Matrix.GeneralLinearGroup.det_scalar, Fintype.card_fin, Units.val_pow_eq_pow_val,
    ← zpow_natCast, (T).ord_zpow] at hk
  have ha0 := (mul_eq_zero.mp hk).resolve_left (by exact_mod_cast ((B).positive i).ne')
  change ((T).ord (a i : F) : WithTop ℤ) = 0
  simp [ha0]

private theorem positiveCharacter_determinantOrder_eq_realPower
    (f : (Fin (B).length → Multiplicative ℤ) →* ℝ≥0ˣ) :
    ∃ a : Fin (B).length → ℝ,
      (positiveUnitsToComplex.comp f).comp (kpLeviDeterminantOrder σ K) =
        coveredLeviBlockRealPowerCharacter B σ a := by
  classical
  let q : ℝ := LocalField.residueCardinality F
  have hq : 1 < q := by
    dsimp only [q]
    exact_mod_cast LocalField.residueCardinality_gt_one F
  have hq' : 0 < q := lt_trans zero_lt_one hq
  let e (i : Fin (B).length) : Fin (B).length → Multiplicative ℤ := Pi.mulSingle i (Multiplicative.ofAdd (1 : ℤ))
  let c (i : Fin (B).length) : ℝ := ((f (e i) : ℝ≥0) : ℝ)
  let a (i : Fin (B).length) := -(Real.log (c i) / Real.log q)
  have hc (i : Fin (B).length) : 0 < c i :=
    NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr (f (e i)).ne_zero)
  have he (i : Fin (B).length) (k : Multiplicative ℤ) : Pi.mulSingle i k = e i ^ k.toAdd := by
    let m := MonoidHom.mulSingle (fun _ : Fin (B).length => Multiplicative ℤ) i
    change m k = m (Multiplicative.ofAdd 1) ^ k.toAdd
    rw [← map_zpow]
    congr 1
    apply Multiplicative.toAdd.injective
    simp [toAdd_zpow]
  refine ⟨a, MonoidHom.ext fun x => Units.ext ?_⟩
  let k := kpLeviDeterminantOrder σ K x
  change (positiveUnitsToComplex (f k) : ℂ) = _
  have hk : f k = ∏ i : Fin (B).length, f (Pi.mulSingle i (k i)) := by
    rw [← map_prod, Finset.univ_prod_mulSingle]
  rw [coe_positiveUnitsToComplex, coe_coveredLeviBlockRealPowerCharacter, hk, Units.coe_prod,
    NNReal.coe_prod]
  congr 1
  apply Finset.prod_congr rfl
  intro i _
  have hd := (determinant (coveredLeviBlockProjection B σ x i)).ne_zero
  have hkord : FML.ord F (determinant (coveredLeviBlockProjection B σ x i) : F) =
      ((k i).toAdd : WithTop ℤ) := FML.ord_of_ne_zero F hd
  rw [he, map_zpow, Units.val_zpow_eq_zpow_val, NNReal.coe_zpow,
    LocalField.residueNormalizedAbsoluteValue_of_ord_eq F hkord]
  change c i ^ (k i).toAdd = (q ^ (-(k i).toAdd)) ^ a i
  have hpower : q ^ (Real.log (c i) / Real.log q) = c i := by
    rw [Real.rpow_def_of_pos hq', mul_div_cancel₀ _ (Real.log_pos hq).ne', Real.exp_log (hc i)]
  rw [← Real.rpow_intCast, ← Real.rpow_intCast, ← Real.rpow_mul hq'.le, ← hpower,
    ← Real.rpow_mul hq'.le]
  congr 1
  push_cast
  dsimp only [a]
  ring

include hn in
/-- A smooth scalar action of the center becomes unitary after a block determinant twist. -/
theorem exists_coveredLeviBlockRealPower_unitaryCentralCharacter
    {V : Type v} [AddCommGroup V] [Module ℂ V] (ρ : Representation ℂ M V)
    (χ : Subgroup.center M →* ℂˣ)
    (hχ : letI : TopologicalSpace σ.Extension := D.topology;
      IsOpen (χ.ker : Set (Subgroup.center M)))
    (hact : ∀ (z : Subgroup.center M) (v : V), ρ z v = (χ z : ℂ) • v) :
    let _ : TopologicalSpace σ.Extension := D.topology
    ∃ a : Fin (B).length → ℝ, Nonempty (UnitaryCentralCharacter
      (twist (coveredLeviBlockRealPowerCharacter B σ a) ρ)) := by
  let _ : TopologicalSpace σ.Extension := D.topology
  let _ : IsTopologicalGroup σ.Extension := D.isTopologicalGroup
  let q := kpLeviDeterminantOrder σ K
  have hq : IsOpen (q.ker : Set M) := by
    rw [ker_kpLeviDeterminantOrder]
    exact isOpen_kpLeviDeterminantUnit σ D K
  have hfin : (q.comp (Subgroup.center M).subtype).range.FiniteIndex :=
    finiteIndex_range_center_determinantOrder σ hn K
  have hK := isCompact_ker_center_determinantOrder σ D hn K
  let f := (PositiveCharacter.finiteIndexExtension (q.comp (Subgroup.center M).subtype).range
    (CentralUnitarization.normOnImage q hK χ hχ))⁻¹
  obtain ⟨a, ha⟩ := positiveCharacter_determinantOrder_eq_realPower σ K f
  refine ⟨a, ⟨?_⟩⟩
  rw [← ha]
  exact CentralUnitarization.unitaryCentralCharacter q hq hK ρ χ hχ hact

include hn in
/-- An irreducible smooth representation of a covered Levi has a smooth central character. -/
theorem exists_kpLeviCentralCharacter :
    letI : TopologicalSpace σ.Extension := D.topology
    ∀ (τ : SmoothRep.{0, u, v} ℂ M), τ.IsIrreducible →
      ∃ χ : Subgroup.center M →* ℂˣ, IsOpen (χ.ker : Set (Subgroup.center M)) ∧
        ∀ (z : Subgroup.center M) (x : τ), τ.representation z x = (χ z : ℂ) • x := by
  let _ : TopologicalSpace σ.Extension := D.topology
  intro τ hirr
  let _ : IsTopologicalGroup σ.Extension := D.isTopologicalGroup
  let _ : LocallyCompactSpace (GeneralLinear r F) := LocalFieldTopology.generalLinear_locallyCompactSpace F r
  let _ : LocallyCompactSpace σ.Extension := D.locallyCompactSpace
  let _ : T2Space (GeneralLinear r F) := LocalFieldTopology.generalLinear_t2Space F r
  let _ : T2Space σ.Extension := D.t2Space
  let _ : TotallyDisconnectedSpace (GeneralLinear r F) :=
    LocalFieldTopology.generalLinear_totallyDisconnectedSpace F r
  let _ : TotallyDisconnectedSpace σ.Extension := D.totallyDisconnectedSpace
  let _ : SigmaCompactSpace σ.Extension := sigmaCompactSpace_extension σ D hn
  let _ : LocallyCompactSpace M := (kpStandardLevi_isClosed σ D hn K).locallyCompactSpace
  let _ : SigmaCompactSpace M := (kpStandardLevi_isClosed σ D hn K).sigmaCompactSpace
  obtain ⟨χ, hχ⟩ := (Renard.Smooth.centralCharacter.{u, v, v} M (Subgroup.center M) le_rfl).1
    τ τ.representation τ.isSmooth hirr
  obtain ⟨x, hx⟩ := CentralCharacterQuotient.exists_ne_zero_of_isIrreducible hirr
  obtain ⟨U, hU⟩ := τ.isSmooth x
  refine ⟨χ, ?_, hχ⟩
  apply Subgroup.isOpen_mono (H₁ := U.toSubgroup.comap (Subgroup.center M).subtype)
    _ (U.isOpen.preimage continuous_subtype_val)
  intro z hz
  have hz1 := hU ⟨(z : M), hz⟩
  change τ.representation z x = x at hz1
  rw [hχ] at hz1
  apply Units.ext
  apply smul_left_injective ℂ hx
  simpa only [Units.val_one, one_smul] using hz1

include hn in
private theorem isUnitarizable_of_kpLeviDeterminantUnit_compactCoefficients
    {V : Type v} [AddCommGroup V] [Module ℂ V] (ρ : Representation ℂ M V)
    (hsm : letI : TopologicalSpace σ.Extension := D.topology; IsSmooth ρ)
    (hirr : ρ.IsIrreducible)
    (hcoeff : letI : TopologicalSpace σ.Extension := D.topology;
      HasCompactSmoothDualCoefficients (ρ.comp (kpLeviDeterminantUnit σ K).subtype))
    (c : letI : TopologicalSpace σ.Extension := D.topology; UnitaryCentralCharacter ρ) :
    IsUnitarizable ρ := by
  let _ : TopologicalSpace σ.Extension := D.topology
  let _ : IsTopologicalGroup σ.Extension := D.isTopologicalGroup
  let _ : LocallyCompactSpace (GeneralLinear r F) := LocalFieldTopology.generalLinear_locallyCompactSpace F r
  let _ : LocallyCompactSpace σ.Extension := D.locallyCompactSpace
  let _ : T2Space (GeneralLinear r F) := LocalFieldTopology.generalLinear_t2Space F r
  let _ : T2Space σ.Extension := D.t2Space
  let _ : LocallyCompactSpace M := (kpStandardLevi_isClosed σ D hn K).locallyCompactSpace
  let H : Subgroup M := kpLeviDeterminantUnit σ K
  have : H.Normal := kpLeviDeterminantUnit_normal σ K
  have : (H ⊔ Subgroup.center M).FiniteIndex := kpLeviDeterminantUnit_sup_center_finiteIndex σ hn K
  refine ⟨c.compactRestrictionPositiveForm H hsm hirr hcoeff fun U => ?_⟩
  obtain ⟨L, hL, hLU⟩ := kpStandardLevi_exists_compact_openSubgroup_subset σ D hn K
    (U : Set M) U.mem_nhds_one
  exact ⟨L, hL, hLU⟩

include hn in
/-- An irreducible cuspidal covered Levi representation with unitary central character is
unitarizable. -/
theorem kpLeviCuspidal_unitarizable_of_unitaryCentralCharacter :
    letI : TopologicalSpace σ.Extension := D.topology
    ∀ (τ : SmoothRep.{0, u, v} ℂ (kpStandardLevi σ K)),
      τ.IsIrreducible → IsKPStandardCuspidal σ D hn K τ →
      UnitaryCentralCharacter τ.representation → IsUnitarizable τ.representation := by
  let _ : TopologicalSpace σ.Extension := D.topology
  intro τ hirr hcusp c
  exact isUnitarizable_of_kpLeviDeterminantUnit_compactCoefficients σ D hn K τ.representation
    τ.isSmooth hirr (kpLeviHarishChandraForward F r n σ D hn K τ hcusp) c

/-- The real block-power character restricts to one on the block determinant units. -/
theorem coveredLeviBlockRealPowerCharacter_comp_determinantUnit (a : Fin (B).length → ℝ) :
    (coveredLeviBlockRealPowerCharacter B σ a).comp
      (kpLeviDeterminantUnit σ K).subtype = 1 := by
  ext x
  let y : M := x.val
  have hy : y ∈ kpLeviDeterminantUnit σ K := x.property
  have hx : kpLeviDeterminantOrder σ K y = 1 := by
    rw [← ker_kpLeviDeterminantOrder] at hy
    exact MonoidHom.mem_ker.mp hy
  change (coveredLeviBlockRealPowerCharacter B σ a y : ℂ) = 1
  rw [coe_coveredLeviBlockRealPowerCharacter]
  push_cast
  apply Finset.prod_eq_one
  intro i _
  let d := determinant (coveredLeviBlockProjection B σ y i)
  have ho : (T).ord (d : F) = 0 := congrArg Multiplicative.toAdd (congrFun hx i)
  have ho' : FML.ord F (d : F) = (0 : ℤ) := by
    rw [FML.ord_of_ne_zero F d.ne_zero]
    change ((T).ord (d : F) : WithTop ℤ) = _
    rw [ho]
  rw [LocalField.residueNormalizedAbsoluteValue_of_ord_eq F ho']
  simp

include hn in
/-- A real block determinant twist unitarizes every irreducible cuspidal covered Levi
representation. -/
theorem exists_kpLeviCuspidalRealUnitarization :
    letI : TopologicalSpace σ.Extension := D.topology
    ∀ (τ : SmoothRep.{0, u, v} ℂ (kpStandardLevi σ K)),
      τ.IsIrreducible → IsKPStandardCuspidal σ D hn K τ →
      ∃ a : Fin (B).length → ℝ,
        IsUnitarizable (twist (coveredLeviBlockRealPowerCharacter B σ a) τ.representation) := by
  let _ : TopologicalSpace σ.Extension := D.topology
  intro τ hirr hcusp
  obtain ⟨χ, hopen, hact⟩ := exists_kpLeviCentralCharacter σ D hn K τ hirr
  obtain ⟨a, ⟨c⟩⟩ := exists_coveredLeviBlockRealPower_unitaryCentralCharacter σ D hn K
    τ.representation χ hopen hact
  let χa := coveredLeviBlockRealPowerCharacter B σ a
  let π : Representation ℂ M τ := τ.representation
  let ρ := twist χa π
  have hχa : IsOpen (χa.ker : Set M) := isOpen_ker_coveredLeviBlockRealPowerCharacter B σ D a
  have hsm : IsSmooth ρ := (isSmooth_twist_iff χa π hχa).mpr τ.isSmooth
  have hirr' : ρ.IsIrreducible := (isIrreducible_twist_iff χa π).mpr hirr
  let H : Subgroup M := kpLeviDeterminantUnit σ K
  have hcoeff : HasCompactSmoothDualCoefficients (ρ.comp H.subtype) := by
    have htriv : χa.comp H.subtype = 1 := coveredLeviBlockRealPowerCharacter_comp_determinantUnit σ K a
    rw [show ρ = twist χa π from rfl, twist_comp, htriv, twist_one]
    exact kpLeviHarishChandraForward F r n σ D hn K τ hcusp
  exact ⟨a, isUnitarizable_of_kpLeviDeterminantUnit_compactCoefficients σ D hn K ρ hsm hirr' hcoeff c⟩

end Langlands.KazhdanPatterson
