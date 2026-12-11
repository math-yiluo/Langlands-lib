import Langlands.BaseChange.CompactSlopeConstantTerm
import Langlands.BaseChange.CyclicInducedRotationTrace
import Langlands.BaseChange.ParahoricOrderSliceFullConstantTerm

/-! # The prescribed-slope trace of a product induction on an order slice -/

noncomputable section

set_option autoImplicit false

namespace Langlands.BaseChange

open GeneralLinear Geometric MeasureTheory HarmonicAnalysis Hecke JacquetLanglands ValuativeRel
open RotationCosetTables MinimalRepresentativeTables BushnellKutzko TwistedVanDijk
open ParabolicConstantTerm

universe u v

attribute [local instance] LocalFieldTopology.t2Space LocalFieldTopology.generalLinear_t2Space
  LocalFieldTopology.generalLinear_locallyCompactSpace
  LocalFieldTopology.generalLinear_secondCountableTopology
  LocalFieldTopology.generalLinear_totallyDisconnectedSpace

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

private theorem compactSlopeLeviCutoff_piTensor {N : ℕ} (B : BlockShape N) (c : Fˣ) (e : ℕ)
    (f : ∀ i, SchwartzBruhat (GeneralLinear (B.size i) F)) :
    SchwartzBruhat.cutoff (isClopen_compactSlopeLeviSet B c e) (SchwartzBruhat.piTensor f) =
      SchwartzBruhat.piTensor (fun i => compactSlopeCutoff (B.size i) c e (f i)) := by
  classical
  apply schwartzBruhat_ext
  intro x
  rw [SchwartzBruhat.cutoff_apply, SchwartzBruhat.piTensor_apply]
  by_cases hx : x ∈ compactSlopeLeviSet B c e
  · rw [Set.indicator_of_mem hx, SchwartzBruhat.piTensor_apply]
    exact Finset.prod_congr rfl fun i _ => by
      rw [compactSlopeCutoff, SchwartzBruhat.cutoff_apply, Set.indicator_of_mem (hx i)]
  · rw [Set.indicator_of_notMem hx]
    have h : ¬ ∀ i, x i ∈ compactSlopeSet (B.size i) c e := hx
    obtain ⟨i, hi⟩ := not_forall.mp h
    symm
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    rw [compactSlopeCutoff, SchwartzBruhat.cutoff_apply, Set.indicator_of_notMem hi]

private theorem compactSlopeCutoff_parahoricOrderSliceTest_eq_zero
    {N e : ℕ} (C : BlockShape N) (c a : Fˣ) (j : ℤ)
    (hc : (LocalFieldData.ofInstances F).ord (c : F) = -j)
    (horder : (e : ℤ) * (LocalFieldData.ofInstances F).ord (a : F) ≠ j * N) :
    compactSlopeCutoff N c e (parahoricOrderSliceTest C a) = 0 := by
  apply schwartzBruhat_ext
  intro g
  rw [compactSlopeCutoff, SchwartzBruhat.cutoff_apply]
  by_cases hg : g ∈ compactSlopeSet N c e
  · have hne : (LocalFieldData.ofInstances F).ord (determinant g : F) ≠
        (LocalFieldData.ofInstances F).ord (a : F) := by
      intro h
      exact horder (h ▸ determinantOrder_of_mem_compactSlopeSet hc hg)
    rw [Set.indicator_of_mem hg, parahoricOrderSliceTest_apply_ord, ite_eq_right fun h => hne h.2]
    rfl
  · rw [Set.indicator_of_notMem hg]
    rfl

section Induction

variable {m : ℕ} (B C : BlockShape (m + 1))
  {V : Fin B.length → Type v} [∀ i, AddCommGroup (V i)] [∀ i, Module ℂ (V i)]
  (π : ∀ i, Representation ℂ (GeneralLinear (B.size i) F) (V i))
  (hπ : ∀ i, IsAdmissible (π i)) (κ : Fˣ →* Circle) (hκ : Continuous κ)
  (A : ∀ i, Module.End ℂ (V i)) (hA : ∀ i, IsKappaIntertwiner κ (π i) (A i))
  [∀ N, MeasurableSpace (GeneralLinear N F)] [∀ N, BorelSpace (GeneralLinear N F)]

set_option hygiene false

local notation "T" => LocalFieldData.ofInstances F
local notation "K" => standardMaximalCompact F (m + 1)

open Classical in
/-- The prescribed-slope trace of a normalized product induction on a
parahoric slice is a sum of products of prescribed-slope block traces. -/
def CyclicInducedSlopeSliceTraceStatement
    (μi : ∀ i, Measure (GeneralLinear (B.size i) F)) [∀ i, (μi i).IsHaarMeasure]
    (μ : Measure (GeneralLinear (m + 1) F)) [μ.IsHaarMeasure] : Prop :=
  (∀ k ∈ K, κ (determinant k) = 1) →
  (∀ i, μi i (standardMaximalCompact F (B.size i)) = 1) →
  μ K = 1 →
  ∀ {ϖ : 𝒪[F]}, Irreducible ϖ →
    ∀ (c a : Fˣ) (e : ℕ) (j : ℤ) (d : Fin B.length → ℕ),
      0 < e → (T).ord (c : F) = -j → (∑ i, (d i : ℤ)) = (T).ord (a : F) →
      (∀ i, (e : ℤ) * d i = j * B.size i) →
      twistedDistribution μ ((T).normalizedProductInduced B π)
        (isAdmissible_normalizedProductInduced B π hπ)
        (inducedKappaIntertwiner B κ hκ π A hA)
        (compactSlopeCutoff (m + 1) c e (parahoricOrderSliceTest C a)) =
        ∑ w : MinimalRepresentatives B C,
          parahoricOrderSliceOrderWeight B (T).residueCardinality (fun i => (d i : ℤ)) *
            ∏ i, twistedDistribution (μi i) (π i) (hπ i) (A i)
              (compactSlopeCutoff (B.size i) c e
                (parahoricOrderSliceTest (parahoricOrderSliceBlockShape B C w i)
                  (parahoricOrderSliceOrderUnit (d i))))

open Classical in
set_option maxHeartbeats 3000000 in
set_option backward.isDefEq.respectTransparency false in
theorem cyclicInducedSlopeSliceTrace
    (μi : ∀ i, Measure (GeneralLinear (B.size i) F)) [∀ i, (μi i).IsHaarMeasure]
    (μ : Measure (GeneralLinear (m + 1) F)) [μ.IsHaarMeasure] :
    CyclicInducedSlopeSliceTraceStatement B C π hπ κ hκ A hA μi μ := by
  intro hκK hμi hμ ϖ hϖ c a e j d he hc horder hslope
  let μM := orbitalDescentLeviHaar F B
  let μU := orbitalDescentRadicalHaar (E := F) B
  let μK := standardCompactHaar F (m + 1)
  let Cut := SchwartzBruhat.cutoff (isClopen_compactSlopeLeviSet B c e)
  let D := twistedDistribution μM (B.blockTensor π) (FiniteTensor.isAdmissible_external π hπ)
    (leviTensorOperator B A)
  let Dcut : Distribution (B.Levi F) := D.comp Cut
  let φ := parahoricOrderSliceTest C a
  let φc := compactSlopeCutoff (m + 1) c e φ
  let ψ := kappaParabolicConstantTerm F B κ hκ φc
  rw [KappaVanDijk.twistedDistribution_inducedKappaIntertwiner B hπ κ hκ A hA μ μM μU μK
    hμ (orbitalDescentLeviHaar_integral F B) (orbitalDescentRadicalHaar_integral B) φc ψ
    (fun x => kappaParabolicConstantTerm_apply_unipotentSubgroup B κ hκ μU
      (orbitalDescentRadicalHaar_integral B) μK φc x)]
  have hψ : ψ = Cut (normalizedParabolicConstantTerm F B φ) := by
    have hct : kappaParabolicConstantTerm F B κ hκ φ =
        normalizedParabolicConstantTerm F B φ := by
      apply schwartzBruhat_ext
      intro x
      rw [kappaParabolicConstantTerm_apply, normalizedParabolicConstantTerm_apply]
      congr 1
      apply integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
      apply integral_congr_ae (Filter.Eventually.of_forall fun k => ?_)
      rw [hκK k.val k.property, Circle.coe_one, one_mul]
    apply schwartzBruhat_ext
    intro x
    change kappaParabolicConstantTerm F B κ hκ φc x = _
    rw [kappaParabolicConstantTerm_compactSlopeCutoff, hct]
  have hD (l : B.Levi F) (hl : B.leviEmbedding F l ∈ K) (f : SchwartzBruhat (B.Levi F)) :
      Dcut (TestFunction.pullback (Distribution.conjugationHomeomorph l) f) = Dcut f := by
    let L := Distribution.conjugationHomeomorph l
    have hcut : Cut (TestFunction.pullback L f) = TestFunction.pullback L (Cut f) := by
      apply schwartzBruhat_ext
      intro x
      change (compactSlopeLeviSet B c e).indicator (fun z => f (L z)) x =
        (compactSlopeLeviSet B c e).indicator f (L x)
      have hmem : L x ∈ compactSlopeLeviSet B c e ↔ x ∈ compactSlopeLeviSet B c e := by
        change (∀ i, l i * x i * (l i)⁻¹ ∈ compactSlopeSet (B.size i) c e) ↔
          ∀ i, x i ∈ compactSlopeSet (B.size i) c e
        exact forall_congr' fun i => by
          simpa only [inv_inv] using mem_compactSlopeSet_conj_iff c e (l i)⁻¹ (x i)
      by_cases hx : x ∈ compactSlopeLeviSet B c e
      · rw [Set.indicator_of_mem hx, Set.indicator_of_mem (hmem.mpr hx)]
      · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem (mt hmem.mp hx)]
    have hdet : determinant (B.leviEmbedding F l) = ∏ i, determinant (l i) := by
      rw [← B.leviInParabolic_val, determinant_blockParabolic, B.leviProjection_section]
    have hscalar : (∏ i, (κ (determinant (l i)) : ℂ)) = 1 := by
      have h := hκK _ hl
      rw [hdet, map_prod] at h
      exact (map_prod Circle.coeHom _ _).symm.trans (congrArg (fun z : Circle => (z : ℂ)) h)
    have hcov (w : PiTensorProduct ℂ V) :
        B.blockTensor π l (leviTensorOperator B A w) =
          (1 : ℂ) • leviTensorOperator B A (B.blockTensor π l w) := by
      have h := blockTensor_leviTensorOperator B κ π A hA l w
      change _ = (∏ i, (κ (determinant (l i)) : ℂ)) • _ at h
      rw [hscalar] at h
      exact h
    change D (Cut (TestFunction.pullback L f)) = D (Cut f)
    rw [hcut]
    have h := twistedDistribution_conjugation_of_measurePreserving μM
      (B.blockTensor π) (FiniteTensor.isAdmissible_external π hπ) (leviTensorOperator B A) l
      ((measurePreserving_mul_right μM l⁻¹).comp (measurePreserving_mul_left μM l)) 1 hcov (Cut f)
    simpa only [D, one_mul] using h
  have hμM : μM = Measure.pi μi := by
    apply (Measure.haarMeasure_eq_iff (leviIntegralCompacts F B) _).mpr
    rw [coe_leviIntegralCompacts,
      show {x : B.Levi F | ∀ i, x i ∈ standardMaximalCompact F (B.size i)} =
        Set.univ.pi (fun i => (standardMaximalCompact F (B.size i) : Set _)) by simp [Set.pi],
      Measure.pi_pi]
    simp [hμi]
  have hproduct (w : MinimalRepresentatives B C) (k : Fin B.length → ℤ) :
      Dcut (parahoricOrderSliceLeviTensor B C w k) =
        ∏ i, twistedDistribution (μi i) (π i) (hπ i) (A i)
          (compactSlopeCutoff (B.size i) c e
            (parahoricOrderSliceTest (parahoricOrderSliceBlockShape B C w i)
              (parahoricOrderSliceOrderUnit (k i)))) := by
    change D (Cut (SchwartzBruhat.piTensor _)) = _
    rw [compactSlopeLeviCutoff_piTensor]
    let f (i : Fin B.length) := compactSlopeCutoff (B.size i) c e
      (parahoricOrderSliceTest (parahoricOrderSliceBlockShape B C w i)
        (parahoricOrderSliceOrderUnit (k i)))
    have htensor (ν : Measure (B.Levi F)) [ν.IsHaarMeasure] (hν : ν = Measure.pi μi) :
        twistedDistribution ν (B.blockTensor π) (FiniteTensor.isAdmissible_external π hπ)
          (leviTensorOperator B A) (SchwartzBruhat.piTensor f) =
          ∏ i, twistedDistribution (μi i) (π i) (hπ i) (A i) (f i) := by
      subst ν
      exact twistedDistribution_external_piTensor μi π hπ A f
    exact htensor μM hμM
  rw [hψ]
  change Dcut (normalizedParabolicConstantTerm F B (parahoricOrderSliceTest C a)) = _
  rw [distribution_full_constantTerm_parahoricOrderSlice B C hϖ a Dcut hD]
  let t := (T).ord (a : F)
  have htotal : (∑ i, d i) = t.toNat := by
    change (∑ i, d i) = ((T).ord (a : F)).toNat
    rw [← horder, ← Nat.cast_sum, Int.toNat_natCast]
  let d₀ (i : Fin B.length) : Fin (t.toNat + 1) :=
    ⟨d i, Nat.lt_succ_of_le ((Finset.single_le_sum (f := d)
      (fun q _ => Nat.zero_le (d q)) (Finset.mem_univ i)).trans_eq htotal)⟩
  have hd₀ : d₀ ∈ parahoricOrderSliceOrders B t := (mem_parahoricOrderSliceOrders B).mpr horder
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [Finset.sum_eq_single_of_mem d₀ hd₀]
  · exact congrArg (fun z =>
      parahoricOrderSliceOrderWeight B (T).residueCardinality (fun i => (d i : ℤ)) * z)
      (hproduct w (fun i => d i))
  · intro k _ hne
    have h : ∃ i, (k i).val ≠ d i := by
      by_contra! h
      exact hne (funext fun i => Fin.ext (h i))
    obtain ⟨i, hi⟩ := h
    rw [hproduct]
    have hzero : (e : ℤ) *
        (T).ord (parahoricOrderSliceOrderUnit (F := F) ((k i).val : ℤ) : F) ≠
        j * B.size i := by
      rw [ord_parahoricOrderSliceOrderUnit, ← hslope i]
      intro h
      have he' : (e : ℤ) ≠ 0 := by exact_mod_cast he.ne'
      have hval := mul_left_cancel₀ he' h
      exact hi (by exact_mod_cast hval)
    rw [Finset.prod_eq_zero (Finset.mem_univ i) (by
      rw [compactSlopeCutoff_parahoricOrderSliceTest_eq_zero _ c _ j hc hzero, map_zero]), mul_zero]

end Induction

end Langlands.BaseChange
