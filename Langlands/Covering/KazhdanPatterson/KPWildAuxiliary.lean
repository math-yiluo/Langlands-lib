import Langlands.Covering.KazhdanPatterson.KPAuxiliaryTrace
import Langlands.Covering.KazhdanPatterson.KPAdelicComparisonReduction

/-! # Supercuspidal auxiliary representations with trivial central character -/

noncomputable section
namespace Langlands.KazhdanPatterson
open MeasureTheory GeneralLinear JacquetLanglands BaseChange HarmonicAnalysis
  AffineGeneric LevelZero ValuativeRel CharZeroLocalField Filter QuotientIntegration TraceFormula
open scoped _root_.Topology
open Classification (HasScalarCharacter)
attribute [local instance high] BaseChange.leftQuotientMeasurableSpace
attribute [local instance] LocalFieldTopology.generalLinear_t2Space
  LocalFieldTopology.generalLinear_locallyCompactSpace LocalFieldTopology.generalLinear_totallyDisconnectedSpace
  LocalFieldTopology.generalLinear_secondCountableTopology

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {m : ℕ}

private theorem principal_of_residueChar_pow (b : F) (j : ℕ)
    (h : valuation F (b ^ (residueChar F ^ j) - 1) < 1) : valuation F (b - 1) < 1 := by
  let p := residueChar F
  let : CharP (Residue F) p := ringChar.charP _
  have hb : valuation F b ≤ 1 := by
    apply (pow_le_one_iff_of_nonneg (show 0 ≤ valuation F b from zero_le) (pow_ne_zero j (residueChar_prime F).ne_zero)).mp
    rw [← map_pow]
    simpa only [sub_add_cancel] using (valuation F).map_add_le h.le (le_of_eq (map_one (valuation F)))
  let u : integers F := ⟨b, hb⟩
  let r := IsLocalRing.residue (integers F)
  have hr : r (u ^ (p ^ j) - 1) = 0 := by
    rw [IsLocalRing.residue_eq_zero_iff, LevelZero.mem_maximalIdeal_iff]
    exact h
  have hz : r (u - 1) = 0 := by
    apply eq_zero_of_pow_eq_zero (n := p ^ j)
    rw [map_sub, map_one, sub_pow_char_pow_of_commute p j (Commute.one_right (r u)), one_pow]
    simpa only [map_sub, map_pow, map_one] using hr
  rw [IsLocalRing.residue_eq_zero_iff, LevelZero.mem_maximalIdeal_iff] at hz
  exact hz

private theorem scalar_radical_of_pow (a : Fˣ) (j : ℕ)
    (h : IsIwahoriRadical ((scalar (n := m+1) (a ^ (residueChar F ^ j))).val - 1)) :
    IsIwahoriRadical ((scalar (n := m+1) a).val - 1) := by
  have ha : valuation F ((a : F) ^ (residueChar F ^ j) - 1) < 1 := by
    simpa [scalar, Matrix.scalar_apply, Matrix.diagonal_pow] using (h 0 0).2 le_rfl
  intro i k
  have ht : valuation F (((scalar (n := m+1) a).val - 1) i k) < 1 := by
    by_cases he : i = k
    · subst k
      simpa [scalar, Matrix.scalar_apply] using principal_of_residueChar_pow _ _ ha
    · simp [scalar, Matrix.scalar_apply, he]
  exact ⟨ht.le, fun _ => ht⟩

private theorem central_mem_of_conj_mem {γ : GeneralLinear (m+1) F}
    (hγ : γ ∈ iwahoriRadical m) (z : Subgroup.center (GeneralLinear (m+1) F))
    (x : GeneralLinear (m+1) F) (h : z.val * (x⁻¹ * γ * x) ∈ iwahoriRadical m) :
    z.val ∈ iwahoriRadical m := by
  have ht : Tendsto (fun j : ℕ => (x⁻¹ * γ * x) ^ (residueChar F ^ j)) atTop (𝓝 1) := by
    have hc := (tendsto_const_nhds (x := x⁻¹) |>.mul (kpAffine_tendsto hγ)).mul
      (tendsto_const_nhds (x := x))
    simp only [mul_one, inv_mul_cancel] at hc
    refine hc.congr fun j => ?_
    simpa only [inv_inv] using (conj_pow (a := x⁻¹) (b := γ) (i := residueChar F ^ j)).symm
  have hz : Tendsto (fun j : ℕ => z.val ^ (residueChar F ^ j)) atTop (𝓝 1) := by
    have hc := (kpAffine_tendsto h).mul ht.inv
    simp only [inv_one, mul_one] at hc
    have hcomm : Commute z.val (x⁻¹ * γ * x) := (Subgroup.mem_center_iff.mp z.property _).symm
    exact hc.congr fun j => by rw [hcomm.mul_pow, mul_inv_cancel_right]
  obtain ⟨j,hj⟩ := (hz.eventually (isOpen_iwahoriRadical.eventually_mem
    ((iwahoriRadical m).one_mem))).exists
  change z.val ^ (residueChar F ^ j) ∈ iwahoriRadical m at hj
  let a := centralScalar (Nat.succ_pos m) z
  have he : scalar a = z.val := scalar_centralScalar _ z
  rw [← he, ← map_pow, mem_iwahoriRadical_iff, ← map_inv, ← inv_pow] at hj
  rw [← he, mem_iwahoriRadical_iff, ← map_inv]
  exact ⟨scalar_radical_of_pow a j hj.1, scalar_radical_of_pow a⁻¹ j hj.2⟩

omit [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
private theorem central_groupCoord_zero (hm : 0 < m) (ϖ : Fˣ)
    (z : Subgroup.center (GeneralLinear (m+1) F)) (i : Fin (m+1)) :
    groupCoord ϖ z.val i = 0 := by
  have hi : i ≠ finRotate (m+1) i := by
    by_cases h : i = Fin.last m
    · rw [h, finRotate_last]
      exact fun he => hm.ne' (congrArg Fin.val he)
    exact (lt_finRotate_of_ne_last h).ne
  rw [← scalar_centralScalar (Nat.succ_pos m) z]
  rw [finRotate_apply] at hi
  simp [groupCoord, coord, Matrix.scalar_apply, hi]

section Average
variable [MeasurableSpace (GeneralLinear (m+1) F)] [BorelSpace (GeneralLinear (m+1) F)]
  {ϖ : Fˣ} {ψ : AddChar (Residue F) ℂ} [Fintype (Residue F)] [DecidableEq (Residue F)]
  {A : Residue F} {γ : GeneralLinear (m+1) F}

set_option maxHeartbeats 600000 in
private theorem centralAverage_selectionTest_ne_zero (hm : 0 < m)
    (hϖ : Iwasawa.IsUniformizingElement (valuation F) ϖ)
    (hKl : kloosterman ψ (m+1) A ≠ 0) (hA : A ≠ 0)
    (hγ : γ ∈ iwahoriRadical m) (hγA : coordProd ϖ γ = A)
    (ν : Measure (LeftQuotient (glCentralizer γ)))
    (ho : orbitalIntegral γ ν ⇑(selectionTest ϖ ψ A) ≠ 0)
    (μZ : Measure (Subgroup.center (GeneralLinear (m+1) F))) [μZ.IsHaarMeasure] :
    ∫ z, orbitalIntegral γ ν (fun x => selectionTest ϖ ψ A (z.val * x)) ∂μZ ≠ 0 := by
  let f := selectionTest (m := m) ϖ ψ A
  let U := {z : Subgroup.center (GeneralLinear (m+1) F) | z.val ∈ iwahoriRadical m}
  have hop : IsOpen U := isOpen_iwahoriRadical.preimage continuous_subtype_val
  have hz : IsClosed (Subgroup.center (GeneralLinear (m+1) F) : Set (GeneralLinear (m+1) F)) :=
    by rw [Subgroup.coe_center, ← Set.centralizer_univ]; exact Set.isClosed_centralizer _
  have hc : IsCompact U := hz.isClosedEmbedding_subtypeVal.isCompact_preimage isCompact_iwahoriRadical
  have hp : 0 < μZ.real U := ENNReal.toReal_pos
    (hop.measure_pos μZ ⟨1,(iwahoriRadical m).one_mem⟩).ne' hc.measure_lt_top.ne
  have he : (fun z : Subgroup.center (GeneralLinear (m+1) F) =>
      orbitalIntegral γ ν (fun x => f (z.val * x))) =
      U.indicator (fun _ => orbitalIntegral γ ν ⇑f) := by
    funext z
    by_cases hzU : z ∈ U
    · rw [Set.indicator_of_mem hzU]
      change z.val ∈ iwahoriRadical m at hzU
      simp only [orbitalIntegral, twistedOrbitalIntegral]
      congr 1
      funext q
      induction q using Quotient.inductionOn with
      | h x =>
        simp only [twistedOrbitFunction_mk, MonoidHom.id_apply, f]
        by_cases hx : x⁻¹ * γ * x ∈ iwahoriRadical m
        · have hd := (coordProd_conj hϖ hγ hx).trans hγA
          have heq : coordProd ϖ (z.val * (x⁻¹ * γ * x)) = coordProd ϖ (x⁻¹ * γ * x) := by
            unfold coordProd
            apply Finset.prod_congr rfl
            intro i _
            rw [groupCoord_mul hϖ hzU hx, central_groupCoord_zero hm, zero_add]
          rw [selectionTest_apply_of_mem ϖ ψ A hKl hA ((iwahoriRadical m).mul_mem hzU hx)
            (heq.trans hd), selectionTest_apply_of_mem ϖ ψ A hKl hA hx hd]
        · have hzx : z.val * (x⁻¹ * γ * x) ∉ iwahoriRadical m :=
            fun h => hx ((iwahoriRadical m).mul_mem_cancel_left hzU |>.mp h)
          rw [selectionTest_apply_of_not_mem ϖ ψ A hzx, selectionTest_apply_of_not_mem ϖ ψ A hx]
    · rw [Set.indicator_of_notMem hzU]
      have hzero : twistedOrbitFunction (MonoidHom.id _) γ (fun x => f (z.val * x)) = 0 := by
        funext q
        induction q using Quotient.inductionOn with
        | h x => exact selectionTest_apply_of_not_mem ϖ ψ A (fun h => hzU (central_mem_of_conj_mem hγ z x h))
      simp only [orbitalIntegral, twistedOrbitalIntegral, hzero, Pi.zero_apply, integral_zero]
  change ∫ z, orbitalIntegral γ ν (fun x => f (z.val * x)) ∂μZ ≠ 0
  rw [he, integral_indicator_const _ hop.measurableSet]
  exact smul_ne_zero hp.ne' ho

end Average

/-- At every finite place in characteristic zero there is a supercuspidal representation
of rank at least two with trivial scalar character. -/
def KPWildAuxiliaryStatement : Prop :=
  ∀ {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [CharZero F] {m : ℕ}, 0 < m →
    ∃ π : SmoothRep.{0,0,0} ℂ (GeneralLinear (m+1) F),
      π.representation.IsIrreducible ∧ IsSupercuspidal π.representation ∧
      IsSquareIntegrable π.representation ∧ HasScalarCharacter π.representation scalar 1

set_option maxHeartbeats 800000 in
theorem kpWildAuxiliary : KPWildAuxiliaryStatement := by
  intro F _ _ _ _ _ m hm
  let : MeasurableSpace (GeneralLinear (m+1) F) := borel _
  have : BorelSpace (GeneralLinear (m+1) F) := ⟨rfl⟩
  let μ : Measure (GeneralLinear (m+1) F) := Measure.haar
  have : μ.IsHaarMeasure := by unfold μ; infer_instance
  have hclosed : IsClosed (Subgroup.center (GeneralLinear (m+1) F) : Set (GeneralLinear (m+1) F)) :=
    by rw [Subgroup.coe_center, ← Set.centralizer_univ]; exact Set.isClosed_centralizer _
  have : LocallyCompactSpace (Subgroup.center (GeneralLinear (m+1) F)) := hclosed.locallyCompactSpace
  let μZ : Measure (Subgroup.center (GeneralLinear (m+1) F)) := Measure.haar
  have : μZ.IsHaarMeasure := by unfold μZ; infer_instance
  obtain ⟨ϖ,hϖ⟩ := Iwasawa.exists_isUniformizingElement F
  let := Fintype.ofFinite (Residue F)
  classical
  obtain ⟨ψ,hψ⟩ := exists_addChar_ne_one (k := Residue F)
  obtain ⟨A,hA,hKl⟩ := exists_kloosterman_ne_zero ψ hψ (m+1)
  obtain ⟨γ,hγ,hγA⟩ := selectionSet_nonempty (m := m) hϖ A
  have hreg := isRegularSemisimple_of_coordProd_ne_zero hϖ hγ (hγA ▸ hA)
  obtain ⟨⟨μγ,hg1,hg2⟩,hq⟩ := (orbitalMeasureExistence F F 1 1 (m+1) isCyclicAlgebra_one μ μ).1 γ hreg
  obtain ⟨ν,hν⟩ := hq μγ
  have ho := orbitalIntegral_selectionTest_ne_zero hϖ hKl hA hγ hγA μ μγ ν hν
  have hn := centralAverage_selectionTest_ne_zero hm hϖ hKl hA hγ hγA ν ho μZ
  obtain ⟨W,_,_,ρ,ha,hi,_,hcent,hd⟩ : ∃ (W : Type) (_ : AddCommGroup W) (_ : Module ℂ W)
      (ρ : Representation ℂ (GeneralLinear (m+1) F) W) (ha : IsAdmissible ρ),
      ρ.IsIrreducible ∧ IsTemperedRep ρ ∧ HasCentralCharacterRep ρ 1 ∧
      Character.distribution μ ρ ha (selectionTest ϖ ψ A) ≠ 0 := by
    by_contra! h
    apply hn
    simpa only [MonoidHom.one_apply, Units.val_one, one_mul] using
      centralAverage_orbitalIntegral_eq_zero_of_temperedTraces (Nat.succ_pos m) μ 1
        (by simp) (by simp) (selectionTest ϖ ψ A)
        (fun W wg wm ρ ha hi hp hc => h W wg wm ρ ha hi hp hc) μZ γ hreg μγ ν hν
  have hsc := isSupercuspidal_of_distribution_selectionTest_ne_zero hϖ hψ ρ ha hi μ hd
  let c : UnitaryCentralCharacter ρ := ⟨1, by simp, by simp, hcent⟩
  have hess : IsEssentiallySquareIntegrable ρ := by
    obtain ⟨t,_,hs⟩ := exists_isSquareIntegrable_realPowerTwist (Nat.succ_pos m) ρ hi hsc
    rw [determinantNorm_ofInstances_eq] at hs
    exact ⟨-t, by rw [neg_neg]; exact hs⟩
  have : Nontrivial W := IsSimpleModule.nontrivial (MonoidAlgebra ℂ (GeneralLinear (m+1) F)) ρ.asModule
  have hs := hess.isSquareIntegrable_of_unitaryCentralCharacter (Nat.succ_pos m) c
  exact ⟨SmoothRep.of ρ ha.1,hi,hsc,hs,fun a v => hcent (scalarToCenter a) v⟩

open IsDedekindDomain NumberField GlobalClassFieldTheory.Reciprocity
attribute [local instance] trivialCoefficientAction finitePlaceLocalArtinCompletionValuativeRel
  finitePlaceLocalArtinCompletionIsNonarchimedeanLocalField

/-- A supercuspidal component at any finite place, including those dividing the degree. -/
theorem KPTraceCoverData.exists_trivial_component {K : Type} [Field K] [NumberField K]
    {n r : ℕ} [NeZero n] {c : ℤ} {hζ : (primitiveRoots n K).Nonempty}
    (C : KPTraceCoverData hζ (r+1) c) (v : HeightOneSpectrum (𝓞 K)) (hr : 0 < r) :
    ∃ t : C.Component v, IsSupercuspidal t.π.representation ∧ t.ω = 1 := by
  let E := (HeightOneSpectrum.adicAbv K v).Completion
  let : CharZero E := charZero_of_injective_algebraMap (algebraMap K E).injective
  obtain ⟨D⟩ := C.exists_twistedSplitting v
  obtain ⟨π,hi,hsc,hs,hact⟩ := kpWildAuxiliary (F := E) hr
  exact ⟨⟨D,π,hs,hi,1,hact,fun _ => rfl⟩,hsc,rfl⟩

end Langlands.KazhdanPatterson
