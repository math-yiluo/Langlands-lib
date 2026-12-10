import Langlands.Analysis.Local.FiniteCylinderHaar
import Langlands.Global.SimilitudeTraceHaarNormalization
import Langlands.Shimura.Unitary.KottwitzSplitChartTangentHaar

/-! # Existence of finite adelic similitude Haar products -/

noncomputable section

open Filter Function MeasureTheory MeasureTheory.Measure Module Set
open scoped ENNReal NNReal TensorProduct

set_option autoImplicit false

namespace Langlands.Shimura.AlgebraInvolution

open Langlands.Global Langlands.Shimura.KottwitzGlobal

variable {B : Type} [Ring B] [Nontrivial B] [Algebra ℚ B] [Module.Finite ℚ B]
  (σ : AlgebraInvolution ℚ B)

local notation "V" => FinitePlace ℚ
local notation "Fv" v:max => FiniteCompletion ℚ v
local notation "J" s:max v:max =>
  AlgebraInvolution.similitudes (AlgebraInvolution.baseChange s (Fv v))
local notation "K" s:max v:max Λ:max =>
  AlgebraInvolution.orderCongruenceSubgroup (AlgebraInvolution.baseChange s (Fv v))
    (localCompletedOrder Λ v) 1
local notation "U₁" s:max v:max Λ:max => SetLike.coe (K s v Λ)

private local instance (v : V) : TopologicalSpace (Fv v ⊗[ℚ] B) := moduleTopology (Fv v) _
private local instance (v : V) : IsTopologicalRing (Fv v ⊗[ℚ] B) :=
  IsModuleTopology.isTopologicalRing (Fv v) _
private local instance (s : AlgebraInvolution ℚ B) (v : V) : MeasurableSpace (J s v) := borel _
private local instance (s : AlgebraInvolution ℚ B) (v : V) : BorelSpace (J s v) := ⟨rfl⟩

attribute [local instance] finiteAdelicBorel

set_option maxHeartbeats 850000 in
/-- A positive product of the convergence-normalized base masses determines
a finite adelic Haar measure with the specified cylinder formula. -/
theorem exists_isCongruenceTamagawaFiniteProduct_of_hasProd_base
    (Λ : Subring B) (hfg : Λ.toAddSubgroup.FG) (hspan : Submodule.span ℚ (Λ : Set B) = ⊤)
    (g : ∀ v : V, Measure (J σ v)) (hg : ∀ v, (g v).IsHaarMeasure)
    (factor : V → ℝ≥0) (residue : ℝ≥0) (hresidue : 0 < residue) (baseMass : ℝ≥0)
    (hbaseMass : 0 < baseMass)
    (hprod : HasProd (fun v => factor v * (g v (U₁ σ v Λ)).toNNReal) baseMass) :
    ∃ μ : Measure σ.FiniteAdelicPoints, μ.IsHaarMeasure ∧
      σ.IsCongruenceTamagawaFiniteProduct Λ g factor residue μ := by
  classical
  let base : Set σ.FiniteAdelicPoints := {x | ∀ v : V, σ.finiteLocalMap v x ∈ K σ v Λ}
  have hK (v : V) := σ.isCompact_isOpen_localCompletedOrderCongruence Λ hfg hspan
    (N := 1) one_ne_zero v
  obtain ⟨b, hb⟩ := exists_order_basis_span Λ hfg hspan
  have hbase : base = σ.congruencePoints Λ 1 :=
    Set.ext fun x => (σ.mem_congruencePoints_iff_local hb one_ne_zero x).symm
  have hbaseC : IsCompact base := hbase ▸
    (σ.isCompact_isOpen_congruencePoints Λ hfg hspan (N := 1) one_ne_zero).1
  have hbaseO : IsOpen base := hbase ▸
    (σ.isCompact_isOpen_congruencePoints Λ hfg hspan (N := 1) one_ne_zero).2
  let : T2Space (FiniteAdeles ℚ) := Shimura.t2Space_finiteAdeles ℚ
  let : T2Space σ.FiniteAdelicPoints := σ.points_t2Space (FiniteAdeles ℚ)
  let : LocallyCompactSpace (FiniteAdeles ℚ) := finiteAdeles_locallyCompactSpace ℚ
  let : LocallyCompactSpace σ.FiniteAdelicPoints := σ.points_locallyCompactSpace (FiniteAdeles ℚ)
  let : BorelSpace σ.FiniteAdelicPoints := ⟨rfl⟩
  let m : Measure σ.FiniteAdelicPoints := Measure.haar
  have : m.IsHaarMeasure := inferInstanceAs (Measure.haar : Measure σ.FiniteAdelicPoints).IsHaarMeasure
  have hmpos : m base ≠ 0 := (hbaseO.measure_pos m ⟨1, fun v =>
    (_root_.map_one (σ.finiteLocalMap v)).symm ▸ (K σ v Λ).one_mem⟩).ne'
  have hmfin : m base ≠ ∞ := hbaseC.measure_lt_top.ne
  let c : ℝ≥0∞ := (↑(baseMass / residue) : ℝ≥0∞) / m base
  have hcpos : c ≠ 0 := ENNReal.div_ne_zero.mpr
    ⟨by simp [hbaseMass.ne', hresidue.ne'], hmfin⟩
  have hcfin : c ≠ ∞ := ENNReal.div_ne_top ENNReal.coe_ne_top hmpos
  let μ := c • m
  have : μ.IsHaarMeasure := Measure.IsHaarMeasure.smul m hcpos hcfin
  have hμ : μ base = ↑(baseMass / residue) := by
    rw [Measure.smul_apply, smul_eq_mul, ENNReal.div_mul_cancel hmpos hmfin]
  refine ⟨μ, inferInstance, hK, hresidue, hbaseC, hbaseO, ?_, ?_⟩
  · change μ base ≠ 0
    rw [hμ]
    exact_mod_cast div_ne_zero hbaseMass.ne' hresidue.ne'
  intro U hU hcof C _ _
  let s := (Filter.eventually_cofinite.mp hcof).toFinset
  have hs (v : V) (hv : v ∉ s) : U v = U₁ σ v Λ := by
    by_contra hv'
    exact hv ((Filter.eventually_cofinite.mp hcof).mem_toFinset.mpr hv')
  let : ∀ v : V, LocallyCompactSpace (Fv v) := fun v =>
    AdelicSpaceLevelTopologyProof.finiteCompletion_locallyCompactSpace ℚ v
  let : ∀ v : V, SecondCountableTopology (Fv v) := finiteCompletion_secondCountableTopology ℚ
  let : ∀ v : V, LocallyCompactSpace (J σ v) := fun v => σ.points_locallyCompactSpace (Fv v)
  let : ∀ v : V, SecondCountableTopology (J σ v) := fun v =>
    Shimura.KottwitzLocal.points_secondCountableTopology σ (Fv v)
  let : ∀ v : V, (g v).IsHaarMeasure := hg
  have hlift (a : ∀ v : s, J σ v) :
      ∃ x : σ.FiniteAdelicPoints, (∀ v : s, σ.finiteLocalMap v x = a v) ∧
        ∀ v, v ∉ s → σ.finiteLocalMap v x ∈ K σ v Λ := by
    let a' (v : V) : σ.Points (Fv v) := if hv : v ∈ s then a ⟨v, hv⟩ else 1
    obtain ⟨x, hx⟩ := σ.exists_finiteAdelicPoints_insert s a'
    refine ⟨x, fun v => ?_, fun v hv => ?_⟩
    · exact (hx v).trans ((ite_eq_left v.property).trans (dite_eq_left v.property))
    · have h := (hx v).trans (ite_eq_right hv)
      exact h.symm ▸ (K σ v Λ).one_mem
  have hcross : μ C * (∏ v : s, g v (U₁ σ v Λ)) = μ base * (∏ v : s, g v (U v)) :=
    Langlands.measure_cylinder_mul_prod («J» := fun v => J σ v) (fun v => σ.finiteLocalMap v)
      (fun v => K σ v Λ) hK
      hbaseC hbaseO s hlift μ g U (fun v => (hU v).2) hs
  have hKpos (v : V) : g v (U₁ σ v Λ) ≠ 0 :=
    ((hK v).2.measure_pos _ ⟨1, (K σ v Λ).one_mem⟩).ne'
  have hKfin (v : V) : g v (U₁ σ v Λ) ≠ ∞ := (hK v).1.measure_lt_top.ne
  have hUfin (v : V) : g v (U v) ≠ ∞ := by
    have hcompact : IsCompact (X := J σ v) (U v) := (hU v).1
    exact (hcompact.measure_lt_top (μ := g v)).ne
  let r (v : V) : ℝ≥0 := if v ∈ s then (g v (U v)).toNNReal / (g v (U₁ σ v Λ)).toNNReal else 1
  have hr : HasProd r (∏ v ∈ s, r v) :=
    hasProd_prod_of_ne_finset_one fun v hv => ite_eq_right hv
  have hfac (v : V) : factor v * (g v (U₁ σ v Λ)).toNNReal * r v =
      factor v * (g v (U v)).toNNReal := by
    by_cases hv : v ∈ s
    · have hpos : (g v (U₁ σ v Λ)).toNNReal ≠ 0 :=
        ENNReal.toNNReal_ne_zero.mpr ⟨hKpos v, hKfin v⟩
      rw [show r v = _ from ite_eq_left hv, mul_assoc, mul_div_cancel₀ _ hpos]
    · rw [show r v = 1 from ite_eq_right hv, mul_one, hs v hv]
  have hprodU : HasProd (fun v => factor v * (g v (U v)).toNNReal)
      (baseMass * ∏ v ∈ s, r v) :=
    (funext hfac) ▸ hprod.mul hr
  refine ⟨_, hprodU, ?_⟩
  have hprod_pos : (∏ v : s, g v (U₁ σ v Λ)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun v _ => hKpos v
  have hprod_fin : (∏ v : s, g v (U₁ σ v Λ)) ≠ ∞ := ENNReal.prod_ne_top fun v _ => hKfin v
  apply (ENNReal.mul_left_inj hprod_pos hprod_fin).mp
  rw [hcross, hμ]
  have hr_prod : (↑(∏ v ∈ s, r v) : ℝ≥0∞) * ∏ v : s, g v (U₁ σ v Λ) =
      ∏ v : s, g v (U v) := by
    rw [← Finset.prod_coe_sort, ENNReal.ofNNReal_finsetProd, ← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro v _
    rw [show r v = _ from ite_eq_left v.property,
      ENNReal.coe_div (ENNReal.toNNReal_ne_zero.mpr ⟨hKpos v, hKfin v⟩),
      ENNReal.coe_toNNReal (hKfin v), ENNReal.coe_toNNReal (hUfin v),
      ENNReal.div_mul_cancel (hKpos v) (hKfin v)]
  have hr_div : (baseMass * ∏ v ∈ s, r v) / residue =
      (baseMass / residue) * ∏ v ∈ s, r v := by
    rw [div_eq_mul_inv, div_eq_mul_inv, mul_right_comm]
  rw [hr_div, ENNReal.coe_mul, mul_assoc, hr_prod]

section ChosenHaar

variable (Λ : Subring B) (hfg : Λ.toAddSubgroup.FG)
  (hspan : Submodule.span ℚ (Λ : Set B) = ⊤)
  (g : ∀ v : V, Measure (J σ v)) (hg : ∀ v, (g v).IsHaarMeasure)
  (factor : V → ℝ≥0) (residue : ℝ≥0) (hresidue : 0 < residue) (baseMass : ℝ≥0)
  (hbaseMass : 0 < baseMass)
  (hprod : HasProd (fun v => factor v * (g v (U₁ σ v Λ)).toNNReal) baseMass)

/-- The finite adelic Haar measure normalized by the convergent base masses. -/
def congruenceTamagawaFiniteProductHaar : Measure σ.FiniteAdelicPoints :=
  (σ.exists_isCongruenceTamagawaFiniteProduct_of_hasProd_base
    Λ hfg hspan g hg factor residue hresidue baseMass hbaseMass hprod).choose

theorem congruenceTamagawaFiniteProductHaar_spec :
    (σ.congruenceTamagawaFiniteProductHaar
      Λ hfg hspan g hg factor residue hresidue baseMass hbaseMass hprod).IsHaarMeasure ∧
    σ.IsCongruenceTamagawaFiniteProduct Λ g factor residue
      (σ.congruenceTamagawaFiniteProductHaar
        Λ hfg hspan g hg factor residue hresidue baseMass hbaseMass hprod) :=
  (σ.exists_isCongruenceTamagawaFiniteProduct_of_hasProd_base
    Λ hfg hspan g hg factor residue hresidue baseMass hbaseMass hprod).choose_spec

end ChosenHaar

end Langlands.Shimura.AlgebraInvolution
