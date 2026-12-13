import Langlands.Covering.KazhdanPatterson.SimultaneousIwahori
import Langlands.Representation.Jacquet.LocalCharacterComparison
import Langlands.Representation.Character.CharacterValueTransport

/-! # Evaluating Jacquet distributions on a common translated test -/

noncomputable section

namespace Langlands.Jacquet

open HarmonicAnalysis JacquetLanglands MeasureTheory

universe uG uV

section LocalTests

variable {G : Type uG} [Group G] [TopologicalSpace G] [NonarchimedeanGroup G]
  [T2Space G] [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G]
  {V : Type uV} [AddCommGroup V] [Module ℂ V]
  {ρ : Representation ℂ G V}

/-- The prescribed values are obtained by translating one test function. -/
def HasCommonTranslatedTest {ι : Type*} (ρ : Representation ℂ G V) (hρ : IsAdmissible ρ)
    (ν : Measure G) [ν.IsHaarMeasure] (g : ι → G) (c : ι → ℂ) : Prop :=
  ∃ f : SchwartzBruhat G, ∀ i, Character.distribution ν ρ hρ
    (Hecke.TestFunction.leftTranslate (g i) f) = c i

private theorem distribution_indicator_eq_trace (hρ : IsAdmissible ρ)
    (μ : Measure G) [μ.IsHaarMeasure] {K : OpenSubgroup G} (hK : IsCompact (K : Set G))
    (g : G) :
    Character.distribution μ ρ hρ (Hecke.TestFunction.leftTranslate g
      (Hecke.HeckeAlgebra.normalizedIndicator μ K hK)) =
      LinearMap.trace ℂ _ (compressedAction ρ hρ.1 K hK g) := by
  let ε : SchwartzBruhat G := Hecke.HeckeAlgebra.normalizedIndicator μ K hK
  let f := Hecke.TestFunction.leftTranslate g ε
  let E := fixedVectors ρ K.toSubgroup
  let : FiniteDimensional ℂ E := hρ.2 K
  let p := Hecke.fixedProjection μ ρ hρ.1 K hK
  let j := (ρ g).comp E.subtype
  have hfactor : (Character.finiteRankIntegratedAction μ ρ hρ f).val = j.comp p := by
    rw [Character.finiteRankIntegratedAction_coe]
    exact LinearMap.ext fun v => Hecke.integratedAction_leftTranslate μ ρ hρ.1 g ε v
  have hp (v : V) : (p v : V) = Compact.averageMap ρ hρ.1 K hK v := by
    let A := Hecke.heckeAction μ ρ hρ.1 (Hecke.HeckeAlgebra.normalizedIndicator μ K hK)
    change A v = _
    have hA := map_averageMap_of_forall_eq ρ hρ.1 K hK A v (A v)
      (fun k => Hecke.Homomorphism.heckeAction_normalizedIndicator_translate μ ρ hρ.1 K hK
        k.property v)
    change Hecke.heckeAction μ ρ hρ.1 (Hecke.HeckeAlgebra.normalizedIndicator μ K hK)
      (Compact.averageMap ρ hρ.1 K hK v) = A v at hA
    rw [Hecke.heckeAction_normalizedIndicator_of_fixed μ ρ hρ.1 K hK
      (Compact.averageMap_mem_fixedVectors ρ hρ.1 K hK v)] at hA
    exact hA.symm
  have hcomp : p.comp j = compressedAction ρ hρ.1 K hK g :=
    LinearMap.ext fun v => Subtype.ext (hp (ρ g (v : V)))
  change Character.distribution μ ρ hρ f = _
  rw [Character.distribution_apply, FiniteRankEnd.trace_eq_of_factorization _ p j hfactor, hcomp]

omit [T2Space G] [LocallyCompactSpace G] [BorelSpace G] in
private theorem support_translated_indicator (μ : Measure G) [μ.IsHaarMeasure]
    {K : OpenSubgroup G} (hK : IsCompact (K : Set G)) (g : G) {x : G}
    (hx : x ∈ Function.support (Hecke.TestFunction.leftTranslate g
      (Hecke.HeckeAlgebra.normalizedIndicator μ K hK))) : g⁻¹ * x ∈ K := by
  by_contra h
  apply hx
  change Hecke.HeckeAlgebra.normalizedIndicator μ K hK (g⁻¹ * x) = 0
  rw [Hecke.HeckeAlgebra.normalizedIndicator_apply, Set.indicator_of_notMem h, mul_zero]

private theorem distribution_indicator_twist (hρ : IsAdmissible ρ)
    (μ : Measure G) [μ.IsHaarMeasure] {K : OpenSubgroup G} (hK : IsCompact (K : Set G))
    (χ : G →* ℂˣ) (hχ : IsOpen (χ.ker : Set G)) (hker : K.toSubgroup ≤ χ.ker)
    (htw : IsAdmissible (twist χ ρ)) (g : G) :
    let f := Hecke.TestFunction.leftTranslate g (Hecke.HeckeAlgebra.normalizedIndicator μ K hK)
    Character.distribution μ (twist χ ρ) htw f = (χ g : ℂ) * Character.distribution μ ρ hρ f := by
  intro f
  have hloc : IsLocallyConstant fun x : G => (χ x : ℂ) := by
    refine (IsLocallyConstant.iff_exists_open _).mpr fun x => ?_
    refine ⟨(fun y => x⁻¹ * y) ⁻¹' (χ.ker : Set G),
      hχ.preimage (continuous_const.mul continuous_id), ?_, fun y hy => ?_⟩
    · simp
    · have hy' : χ (x⁻¹ * y) = 1 := hy
      rw [map_mul, map_inv, inv_mul_eq_one] at hy'
      rw [hy']
  have hw : Character.weightedTest χ hloc f = (χ g : ℂ) • f := by
    apply Subtype.ext
    funext x
    change (χ x : ℂ) * f x = (χ g : ℂ) * f x
    by_cases hx : f x = 0
    · rw [hx, mul_zero, mul_zero]
    · have hxW : χ (g⁻¹ * x) = 1 := hker (support_translated_indicator μ hK g hx)
      rw [map_mul, map_inv, inv_mul_eq_one] at hxW
      rw [hxW]
  rw [Character.distribution_twist_weightedTest μ ρ hρ χ hloc htw f, hw, map_smul, smul_eq_mul]

end LocalTests

section Comparison

variable {G : Type uG} [Group G] [TopologicalSpace G] [NonarchimedeanGroup G]
  [T2Space G] [LocallyCompactSpace G] [TotallyDisconnectedSpace G]
  {V : Type uV} [AddCommGroup V] [Module ℂ V]
  {ρ : Representation ℂ G V}

open Filter Topology

private theorem jacquet_indicator_eq_ambient (hρ : IsAdmissible ρ)
    {N M Nbar : Subgroup G} (hMN : M ≤ Subgroup.normalizer N)
    (hJ : IsAdmissible (action ρ N M hMN)) [MeasurableSpace G] [BorelSpace G]
    [LocallyCompactSpace M] [MeasurableSpace M] [BorelSpace M]
    (μ : Measure G) [μ.IsHaarMeasure] (ν : Measure M) [ν.IsHaarMeasure]
    {K : OpenSubgroup G} (hK : IsCompact (K : Set G)) (m : M)
    (h : IsIwahoriContraction K N M Nbar (m : G))
    (hKM : IsCompact (K.comap M.subtype continuous_subtype_val : Set M))
    {U : Set G} (hKU : ∀ k ∈ K, (m : G) * k ∈ U) {c : ℂ}
    (hval : ∀ f : SchwartzBruhat G, Function.support f ⊆ U →
      Character.distribution μ ρ hρ f = c * ∫ x, f x ∂μ) :
    Character.distribution ν (action ρ N M hMN) hJ (Hecke.TestFunction.leftTranslate m
      (Hecke.HeckeAlgebra.normalizedIndicator ν _ hKM)) = c := by
  let g := m.val
  let ε : SchwartzBruhat G := Hecke.HeckeAlgebra.normalizedIndicator μ K hK
  let f := Hecke.TestFunction.leftTranslate g ε
  have hs : Function.support f ⊆ U := by
    intro x hx
    simpa [g] using hKU (g⁻¹ * x) (support_translated_indicator μ hK g hx)
  have hmass : (∫ x, f x ∂μ) = 1 := by
    rw [← integral_mul_left_eq_self (fun x => f x) g]
    simp only [f, Hecke.TestFunction.leftTranslate_apply, inv_mul_cancel_left]
    exact Hecke.Homomorphism.integral_normalizedIndicator μ K hK
  have htrace := hval f hs
  rw [distribution_indicator_eq_trace hρ μ hK g, hmass, mul_one] at htrace
  rw [distribution_indicator_eq_trace hJ ν hKM m]
  let KM := K.comap M.subtype continuous_subtype_val
  let σ := action ρ N M hMN
  let Z : Module.End ℂ (fixedVectors (action ρ N M hMN) (K.toSubgroup.comap M.subtype)) :=
    compressedAction σ hJ.1 KM hKM m
  have hpres (v : fixedVectors σ KM.toSubgroup) :
      σ m (v : Coinvariants ρ N) ∈ fixedVectors σ KM.toSubgroup := by
    intro k
    have hk : m⁻¹ * (k : M) * m ∈ KM :=
      (h.levi (k : M) ⟨k.property, (k : M).property⟩).1
    change σ (k : M) (σ m (v : Coinvariants ρ N)) = σ m (v : Coinvariants ρ N)
    have heq : (k : M) * m = m * (m⁻¹ * (k : M) * m) := by group
    rw [← Module.End.mul_apply, ← map_mul, heq, map_mul, Module.End.mul_apply,
      show σ (m⁻¹ * (k : M) * m) v = v from v.property ⟨_, hk⟩]
  have hdesc (v : fixedVectors ρ K.toSubgroup) :
      fixedJacquetMap ρ N M hMN K.toSubgroup (compressedAction ρ hρ.1 K hK (m : G) v) =
        Z (fixedJacquetMap ρ N M hMN K.toSubgroup v) := by
    apply Subtype.ext
    let w : fixedVectors σ KM.toSubgroup := fixedJacquetMap ρ N M hMN K.toSubgroup v
    change mk ρ N (compressedAction ρ hρ.1 K hK (m : G) v : V) =
      Compact.averageMap σ hJ.1 KM hKM (σ m (w : Coinvariants ρ N))
    exact (mk_compressedAction_of_iwahoriContraction ρ hρ.1 hK h hMN v).trans
      (Compact.averageMap_id σ hJ.1 KM hKM _ (hpres w)).symm
  have hdescTrace := trace_compressedAction_mul_of_iwahoriContraction ρ hρ.1 hK h hMN (hρ.2 K)
    1 (Commute.one_right _) Z (fun v => hdesc v)
  rw [mul_one] at hdescTrace
  exact hdescTrace.symm.trans htrace

/-- A common Iwahori basis realizes the character values, multiplied by an open-kernel
character, by one translated test on the corresponding twist of the Jacquet module. -/
theorem hasCommonTranslatedTest_of_iwahori {ι : Type*} [Finite ι] (hρ : IsAdmissible ρ)
    {N M Nbar : Subgroup G} (hM : IsClosed (M : Set G)) (hMN : M ≤ Subgroup.normalizer N)
    (hJ : IsAdmissible (action ρ N M hMN)) [LocallyCompactSpace M]
    [MeasurableSpace M] [BorelSpace M] (ν : Measure M) [ν.IsHaarMeasure]
    (χ : M →* ℂˣ) (hχ : IsOpen (χ.ker : Set M)) (htw : IsAdmissible (twist χ (action ρ N M hMN)))
    (m : ι → M) (hbasis : HasSimultaneousIwahoriBasis N M Nbar (fun i => (m i).val))
    (c : ι → ℂ) (hc : ∀ i, HasCharacterValue ρ hρ (m i).val (c i)) :
    HasCommonTranslatedTest (twist χ (action ρ N M hMN)) htw ν m (fun i => (χ (m i) : ℂ) * c i) := by
  let : MeasurableSpace G := borel G
  have : BorelSpace G := ⟨rfl⟩
  let μ : Measure G := Measure.haar
  choose U hU hmU hval using fun i => hc i μ
  obtain ⟨S, hS, hSW⟩ := Topology.IsInducing.subtypeVal.isOpen_iff.mp hχ
  have h1S : (1 : G) ∈ S := by
    have h1 : (1 : M) ∈ (χ.ker : Set M) := χ.ker.one_mem
    rw [← hSW] at h1
    exact h1
  let W (i : ι) := (fun k : G => (m i).val * k) ⁻¹' U i
  have hW : (⋂ i, W i) ∈ 𝓝 (1 : G) := by
    apply Filter.iInter_mem.mpr
    intro i
    exact ((hU i).preimage (continuous_const.mul continuous_id)).mem_nhds
      (by simpa using hmU i)
  obtain ⟨K, hK, hsub, h⟩ := hbasis _ (inter_mem (hS.mem_nhds h1S) hW)
  let KM := K.comap M.subtype continuous_subtype_val
  have hKM : IsCompact (KM : Set M) := hM.isClosedEmbedding_subtypeVal.isCompact_preimage hK
  have hker : KM.toSubgroup ≤ χ.ker := by
    intro x hx
    change x ∈ (χ.ker : Set M)
    rw [← hSW]
    exact (hsub hx).1
  refine ⟨Hecke.HeckeAlgebra.normalizedIndicator ν KM hKM, fun i => ?_⟩
  rw [distribution_indicator_twist hJ ν hKM χ hχ hker htw (m i)]
  exact congrArg _ (jacquet_indicator_eq_ambient hρ hMN hJ μ ν hK (m i) (h i) hKM
    (fun _ hk => Set.mem_iInter.mp (hsub hk).2 i) (hval i))

end Comparison

end Langlands.Jacquet
