import Langlands.Covering.KazhdanPatterson.KPSupportedRootAverage
import Langlands.Global.IdeleAbsoluteValue

/-! # Selected idèles and their power classes -/

noncomputable section

set_option autoImplicit false

namespace Langlands.KazhdanPatterson

open NumberField IsDedekindDomain GlobalClassFieldTheory.ClassFieldAxiom
open Langlands.GaloisCohomology (UnitsModPow unitsPow)
open Langlands.Global.IdeleAbsoluteValue (full coe_full)
open scoped NNReal

universe u

variable {K : Type u} [Field K] [NumberField K]
  (S : Finset (HeightOneSpectrum (𝓞 K)))

/-- Local units at all infinite places and the finite places of `S`. -/
abbrev KPSelectedPlaceUnits :=
  (∀ w : InfinitePlace K, w.Completionˣ) × (∀ v : S, (v.1.adicCompletion K)ˣ)

/-- The product of the selected local power-class groups. -/
abbrev KPSelectedPlacePowerClasses (n : ℕ) :=
  (∀ w : InfinitePlace K, UnitsModPow w.Completion n) ×
    (∀ v : S, UnitsModPow (v.1.adicCompletion K) n)

/-- Assemble the specified local units and assign one at every other place. -/
def kpSelectedPlaceIdele (a : KPSelectedPlaceUnits S) : supportedRootIdeles K S := by
  classical
  refine ⟨(ContinuousMulEquiv.piUnits.symm a.1, IdeleGroup.finiteIdeleOfFinset S a.2), ?_⟩
  rw [supportedRootIdeles, IdeleGroup.mem_supportedAt_iff]
  intro v hv
  change IdeleGroup.finiteIdeleOfFinset S a.2 v ∈ (v.adicCompletionIntegers K).units
  rw [IdeleGroup.finiteIdeleOfFinset_apply_notMem S a.2 v fun h => hv (Or.inl h)]
  exact Subgroup.one_mem _

@[simp]
theorem kpSelectedPlaceIdele_infinite (a : KPSelectedPlaceUnits S) (w : InfinitePlace K) :
    IdeleGroup.infiniteComponent w (kpSelectedPlaceIdele S a : IdeleGroup K) = a.1 w :=
  congrFun (ContinuousMulEquiv.piUnits.apply_symm_apply a.1) w

@[simp]
theorem kpSelectedPlaceIdele_finite (a : KPSelectedPlaceUnits S) (v : S) :
    IdeleGroup.finiteComponent v.1 (kpSelectedPlaceIdele S a : IdeleGroup K) = a.2 v :=
  IdeleGroup.finiteIdeleOfFinset_apply_mem S a.2 v

@[simp]
theorem kpSelectedPlaceIdele_finite_of_notMem
    (a : KPSelectedPlaceUnits S) (v : HeightOneSpectrum (𝓞 K)) (hv : v ∉ S) :
    IdeleGroup.finiteComponent v (kpSelectedPlaceIdele S a : IdeleGroup K) = 1 :=
  IdeleGroup.finiteIdeleOfFinset_apply_notMem S a.2 v hv

/-- The idelic absolute value of a selected tuple is the product of its local norms. -/
theorem kpSelectedPlaceIdele_norm (a : KPSelectedPlaceUnits S) :
    ((full K (IdeleGroup.equivAdeleRingUnits (kpSelectedPlaceIdele S a : IdeleGroup K)) :
      ℝ≥0) : ℝ) =
      (∏ w : InfinitePlace K, ‖(a.1 w : w.Completion)‖ ^ w.mult) *
        ∏ v : S, ‖(a.2 v : v.1.adicCompletion K)‖ := by
  have hInf (w : InfinitePlace K) :
      ((IdeleGroup.equivAdeleRingUnits
        (kpSelectedPlaceIdele S a : IdeleGroup K)).val.1 w) = (a.1 w).val :=
    congrArg Units.val (kpSelectedPlaceIdele_infinite S a w)
  let N (v : HeightOneSpectrum (𝓞 K)) : ℝ :=
    ‖(IdeleGroup.finiteComponent v (kpSelectedPlaceIdele S a : IdeleGroup K)).val‖
  have hN : Function.mulSupport N ⊆ S := by
    intro v hv
    by_contra hvS
    apply hv
    change ‖(IdeleGroup.finiteComponent v (kpSelectedPlaceIdele S a : IdeleGroup K)).val‖ = 1
    rw [kpSelectedPlaceIdele_finite_of_notMem S a v hvS, Units.val_one, norm_one]
  rw [coe_full]
  change (∏ w : InfinitePlace K, ‖(IdeleGroup.equivAdeleRingUnits
    (kpSelectedPlaceIdele S a : IdeleGroup K)).val.1 w‖ ^ w.mult) * ∏ᶠ v, N v = _
  simp_rw [hInf]
  congr 1
  calc
    ∏ᶠ v, N v = ∏ v ∈ S, N v := finprod_eq_prod_of_mulSupport_subset N hN
    _ = ∏ v : S, N v.1 := (Finset.prod_coe_sort S N).symm
    _ = _ := by simp only [N, kpSelectedPlaceIdele_finite]

/-- Componentwise reduction of selected local units modulo `n`th powers. -/
def kpSelectedPlacePowerClass (n : ℕ) (a : KPSelectedPlaceUnits S) :
    KPSelectedPlacePowerClasses S n :=
  (fun w => QuotientGroup.mk' (unitsPow w.Completion n) (a.1 w),
    fun v => QuotientGroup.mk' (unitsPow (v.1.adicCompletion K) n) (a.2 v))

private theorem exists_pow_mul_of_unitsModPow_eq {F : Type u} [Field F] {n : ℕ}
    {a b : Fˣ} (h : (a : UnitsModPow F n) = b) : ∃ c : Fˣ, a = c ^ n * b := by
  obtain ⟨c, hc⟩ : a / b ∈ unitsPow F n := QuotientGroup.eq_iff_div_mem.mp h
  exact ⟨c, div_eq_iff_eq_mul.mp hc.symm⟩

/-- Local power equivalence of the selected coordinates gives global idelic
power equivalence for their extensions by one. -/
theorem kpSelectedPlaceIdele_eq_pow_mul {n : ℕ} {a b : KPSelectedPlaceUnits S}
    (h : kpSelectedPlacePowerClass S n a = kpSelectedPlacePowerClass S n b) :
    ∃ c : IdeleGroup K,
      (kpSelectedPlaceIdele S a : IdeleGroup K) =
        c ^ n * (kpSelectedPlaceIdele S b : IdeleGroup K) := by
  classical
  choose cInf hcInf using fun w : InfinitePlace K =>
    exists_pow_mul_of_unitsModPow_eq (congrArg (fun q => q.1 w) h)
  choose cFin hcFin using fun v : S =>
    exists_pow_mul_of_unitsModPow_eq (congrArg (fun q => q.2 v) h)
  let c := kpSelectedPlaceIdele S (cInf, cFin)
  refine ⟨c, Prod.ext ?_ ?_⟩
  · apply ContinuousMulEquiv.piUnits.injective
    funext w
    change IdeleGroup.infiniteComponent w (kpSelectedPlaceIdele S a : IdeleGroup K) =
      IdeleGroup.infiniteComponent w ((c : IdeleGroup K) ^ n * kpSelectedPlaceIdele S b)
    rw [map_mul, map_pow]
    simpa only [c, kpSelectedPlaceIdele_infinite] using hcInf w
  · apply Subtype.ext
    funext v
    change IdeleGroup.finiteComponent v (kpSelectedPlaceIdele S a : IdeleGroup K) =
      IdeleGroup.finiteComponent v ((c : IdeleGroup K) ^ n * kpSelectedPlaceIdele S b)
    rw [map_mul, map_pow]
    by_cases hv : v ∈ S
    · simpa only [c, kpSelectedPlaceIdele_finite (v := ⟨v, hv⟩)] using hcFin ⟨v, hv⟩
    · rw [kpSelectedPlaceIdele_finite_of_notMem S a v hv,
        kpSelectedPlaceIdele_finite_of_notMem S (cInf, cFin) v hv,
        kpSelectedPlaceIdele_finite_of_notMem S b v hv, one_pow, one_mul]

private theorem kpSelectedPlacePowerClass_eq (n : ℕ+) (a : KPSelectedPlaceUnits S) :
    supportedIdeleQuotientEquivLocalPowerClasses n S ∅
      (QuotientGroup.mk' (supportedIdelePowerLocalUnitSubgroup n S ∅)
        (kpSelectedPlaceIdele S a)) = kpSelectedPlacePowerClass S n a := by
  change supportedIdelePowerClassMap n S ∅ (kpSelectedPlaceIdele S a) = _
  apply Prod.ext
  · funext w
    change QuotientGroup.mk' _ (IdeleGroup.infiniteComponent w _) = QuotientGroup.mk' _ (a.1 w)
    rw [kpSelectedPlaceIdele_infinite]
  · funext v
    change QuotientGroup.mk' _ (IdeleGroup.finiteComponent v.1 _) = QuotientGroup.mk' _ (a.2 v)
    rw [kpSelectedPlaceIdele_finite]

/-- Summing over tuples of local classes with the inverse of each assembled
representative gives the sum over supported idèle power classes. -/
def KPSelectedPlaceClassSumStatement : Prop :=
  ∀ (n : ℕ+) (a : KPSelectedPlacePowerClasses S n → KPSelectedPlaceUnits S),
    (∀ q, kpSelectedPlacePowerClass S n (a q) = q) →
    ∀ f : SupportedRootClasses K n S → ℂ,
      (∑ᶠ q, f ((QuotientGroup.mk' (supportedIdelePowerLocalUnitSubgroup n S ∅)
        (kpSelectedPlaceIdele S (a q)))⁻¹)) = ∑ᶠ q, f q

theorem kpSelectedPlaceClassSum : KPSelectedPlaceClassSumStatement S := by
  intro n a ha f
  let e : SupportedRootClasses K n S ≃* KPSelectedPlacePowerClasses S n :=
    supportedIdeleQuotientEquivLocalPowerClasses n S ∅
  have hrep (q : KPSelectedPlacePowerClasses S n) :
      QuotientGroup.mk' (supportedIdelePowerLocalUnitSubgroup n S ∅)
        (kpSelectedPlaceIdele S (a q)) = e.symm q :=
    e.eq_symm_apply.mpr ((kpSelectedPlacePowerClass_eq S n (a q)).trans (ha q))
  simp_rw [hrep]
  exact finsum_comp_equiv (e.symm.toEquiv.trans (Equiv.inv _))

end Langlands.KazhdanPatterson
