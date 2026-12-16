import Langlands.Covering.KazhdanPatterson.KPWildAuxiliary
import Langlands.Covering.KazhdanPatterson.KPAffineLinearTrace

/-! # A supercuspidal representation detected by one affine character -/

noncomputable section
namespace Langlands.KazhdanPatterson
open MeasureTheory GeneralLinear JacquetLanglands BaseChange HarmonicAnalysis
  AffineGeneric LevelZero ValuativeRel CharZeroLocalField Filter QuotientIntegration TraceFormula
open GeneralLinear.Iwasawa (diagonalUnits diagonalUnits_val)
open Classification (HasScalarCharacter)
attribute [local instance high] BaseChange.leftQuotientMeasurableSpace
attribute [local instance] LocalFieldTopology.generalLinear_t2Space
  LocalFieldTopology.generalLinear_locallyCompactSpace LocalFieldTopology.generalLinear_totallyDisconnectedSpace
  LocalFieldTopology.generalLinear_secondCountableTopology
open private centralAverage_selectionTest_ne_zero from Langlands.Covering.KazhdanPatterson.KPWildAuxiliary

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {m : ℕ}
local notation "G" => GeneralLinear (m+1) F

private theorem cyclic_products {k : Type*} [Field k] {r : Fin (m+1) → k}
    (hr : ∏ i, r i = 1) :
    ∃ d : Fin (m+1) → k, (∀ i, d i ≠ 0) ∧ ∀ i, d i = r i * d (finRotate (m+1) i) := by
  let d := fun i => ∏ j ∈ Finset.Ici i, r j
  have hn (i) : r i ≠ 0 := fun h => one_ne_zero (hr.symm.trans (Finset.prod_eq_zero (Finset.mem_univ i) h))
  refine ⟨d, fun i => Finset.prod_ne_zero_iff.mpr fun j _ => hn j, fun i => ?_⟩
  by_cases h : i = Fin.last m
  · subst i
    have hl : Finset.Ici (Fin.last m) = {Fin.last m} := by ext j; simp
    have hz : Finset.Ici (0 : Fin (m+1)) = Finset.univ := by ext j; simp
    simp only [d, hl, Finset.prod_singleton, finRotate_last, hz, hr, mul_one]
  have he : Finset.Ici i = insert i (Finset.Ici (finRotate (m+1) i)) := by
    ext j
    simp only [Finset.mem_Ici, Finset.mem_insert]
    have := coe_finRotate_of_ne_last h
    omega
  have hi : i ∉ Finset.Ici (finRotate (m+1) i) := by
    rw [Finset.mem_Ici]
    have := coe_finRotate_of_ne_last h
    omega
  exact (congrArg (fun s => ∏ j ∈ s, r j) he).trans (Finset.prod_insert hi)

omit [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
private theorem diagonal_order (t : Fin (m+1) → Fˣ)
    (ht : ∀ i, valuation F (t i : F) = 1) : IsIwahoriOrder (diagonalUnits t).val := by
  intro i j
  rw [diagonalUnits_val]
  by_cases h : i = j
  · subst j; simp [ht]
  · simp [h]

omit [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
private theorem diagonal_ratios {r : Fin (m+1) → Residue F} (hr : ∏ i, r i = 1) :
    ∃ a : G, IsIwahoriOrder a.val ∧ IsIwahoriOrder (a⁻¹).val ∧
      ∀ i, resOf (a.val i i) * resOf ((a⁻¹).val (finRotate (m+1) i) (finRotate (m+1) i)) = r i := by
  obtain ⟨d, hn, hd⟩ := cyclic_products hr
  choose u hu he using fun i => exists_resOf_eq (d i)
  have hv (i) : valuation F (u i) = 1 := val_eq_one_of_resOf_ne_zero (hu i) (by rw [he]; exact hn i)
  let t (i) := Units.mk0 (u i) (fun h => hn i (by rw [← he, h, resOf_zero]))
  let a : G := diagonalUnits t
  have ha : IsIwahoriOrder a.val := diagonal_order t hv
  have hb : IsIwahoriOrder (a⁻¹).val := by
    dsimp only [a]
    rw [← map_inv]
    apply diagonal_order
    intro i
    simp [t, map_inv₀, hv]
  have hres (i) : resOf (a.val i i) = d i := by simp [a, t, he]
  refine ⟨a,ha,hb,fun i => ?_⟩
  have hmul := ha.resOf_mul_diag hb (finRotate (m+1) i)
  rw [← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.one_apply_eq, resOf_one, hres] at hmul
  rw [hres, hd, mul_assoc, ← hmul, mul_one]

private theorem unit_conjugation {r : Fin (m+1) → Residue F} (hr : ∏ i, r i = 1)
    {ϖ : Fˣ} (hϖ : Iwasawa.IsUniformizingElement (valuation F) ϖ) (ψ : AddChar (Residue F) ℂ) :
    ∃ a : G, Hecke.TestFunction.pullback (Distribution.conjugationHomeomorph a)
      (affineGenericTest ϖ ψ (fun _ => 1)) = affineGenericTest ϖ ψ r := by
  obtain ⟨a,ha,hb,h⟩ := diagonal_ratios hr
  refine ⟨a, ?_⟩
  ext g
  change testFunction ϖ ψ _ (a * g * a⁻¹) = testFunction ϖ ψ r g
  by_cases hg : g ∈ iwahoriRadical m
  · rw [testFunction_of_mem _ _ _ (conj_mem_iwahoriRadical ha hb hg), testFunction_of_mem _ _ _ hg]
    apply congrArg ψ
    apply Finset.sum_congr rfl
    intro i _
    rw [one_mul, groupCoord_conj hϖ ha hb hg, mul_right_comm, h]
  have hg' : a * g * a⁻¹ ∉ iwahoriRadical m := by
    intro hm
    have h' := conj_mem_iwahoriRadical hb (by rw [inv_inv]; exact ha) hm
    apply hg
    simpa [mul_assoc] using h'
  rw [testFunction_of_not_mem _ _ _ hg', testFunction_of_not_mem _ _ _ hg]

/-- A prescribed affine character of constant weight one occurs with multiplicity one
in a supercuspidal representation with trivial scalar action. -/
def KPAffineUnitTraceStatement : Prop :=
  ∀ {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [CharZero F] {m : ℕ}, 0 < m →
    ∀ {ϖ : Fˣ} {ψ : AddChar (Residue F) ℂ},
    Iwasawa.IsUniformizingElement (valuation F) ϖ → ψ ≠ 1 →
    letI : MeasurableSpace (GeneralLinear (m+1) F) := borel _
    haveI : BorelSpace (GeneralLinear (m+1) F) := ⟨rfl⟩
    ∃ π : SmoothRep.{0,0,0} ℂ (GeneralLinear (m+1) F),
      π.representation.IsIrreducible ∧ IsSupercuspidal π.representation ∧
      HasScalarCharacter π.representation scalar 1 ∧
      ∃ hs : IsSquareIntegrable π.representation,
        ∀ (μ : Measure (GeneralLinear (m+1) F)) [μ.IsHaarMeasure],
          Character.distribution μ π.representation hs.isAdmissible
            (affineGenericTest ϖ ψ (fun _ => 1)) =
              (μ.real (iwahoriRadical (F := F) m : Set (GeneralLinear (m+1) F)) : ℂ)

set_option maxHeartbeats 1200000 in
theorem kpAffineUnitTrace : KPAffineUnitTraceStatement := by
  intro F _ _ _ _ _ m hm ϖ ψ hϖ hψ
  let : MeasurableSpace (GeneralLinear (m+1) F) := borel _
  have : BorelSpace (GeneralLinear (m+1) F) := ⟨rfl⟩
  let μ : Measure (GeneralLinear (m+1) F) := Measure.haar
  have : μ.IsHaarMeasure := by unfold μ; infer_instance
  have hclosed : IsClosed (Subgroup.center (GeneralLinear (m+1) F) : Set (GeneralLinear (m+1) F)) :=
    by rw [Subgroup.coe_center, ← Set.centralizer_univ]; exact Set.isClosed_centralizer _
  have : LocallyCompactSpace (Subgroup.center (GeneralLinear (m+1) F)) := hclosed.locallyCompactSpace
  let μZ : Measure (Subgroup.center (GeneralLinear (m+1) F)) := Measure.haar
  have : μZ.IsHaarMeasure := by unfold μZ; infer_instance
  let := Fintype.ofFinite (Residue F)
  classical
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
  refine ⟨SmoothRep.of ρ ha.1,hi,hsc,fun a v => hcent (scalarToCenter a) v,hs,?_⟩
  unfold selectionTest at hd
  rw [map_smul, map_sum] at hd
  obtain ⟨r,hr,hr'⟩ := Finset.exists_ne_zero_of_sum_ne_zero (right_ne_zero_of_smul hd)
  obtain ⟨a,ha'⟩ := unit_conjugation (r := r) (Finset.mem_filter.mp hr).2 hϖ ψ
  have := BaseChange.generalLinear_isMulRightInvariant F _ μ
  have hmp : MeasurePreserving (Distribution.conjugationHomeomorph a) μ μ :=
    (measurePreserving_mul_right μ a⁻¹).comp (measurePreserving_mul_left μ a)
  rw [← ha', Character.distribution_conjugation_of_measurePreserving μ ρ ha a hmp] at hr'
  intro μ' _
  refine (kpAffineLinearTrace hϖ hψ one_ne_zero μ' ρ ha hi).resolve_left fun hz => hr' ?_
  have hscale := distribution_smul_measure μ' ρ ha (Measure.haarScalarFactor μ μ')
    (affineGenericTest ϖ ψ (fun _ => 1))
  simpa only [← Measure.isMulLeftInvariant_eq_smul μ μ', hz, mul_zero] using hscale

#check KPAffineUnitTraceStatement
end Langlands.KazhdanPatterson
