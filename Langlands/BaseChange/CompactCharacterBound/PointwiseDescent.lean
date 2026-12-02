import Langlands.BaseChange.CompactCharacterBound.DescendedFourierBound
import Langlands.HarmonicAnalysis.Distribution.PushforwardLocalDensity
import Langlands.HarmonicAnalysis.Distribution.TensorProduct
import Langlands.JacquetLanglands.LocalCharacter

/-! # Local values of distributions through open embeddings and test pushforwards -/

noncomputable section

namespace Langlands.BaseChange.CompactCharacterBound

open MeasureTheory MeasureTheory.Measure HarmonicAnalysis JacquetLanglands Set Function
  _root_.Topology
open Hecke.TestFunction (characteristic characteristic_apply support_characteristic isCompact_support)

section Superset

variable {X : Type*} [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X]
  [TotallyDisconnectedSpace X]

/-- In a locally compact, Hausdorff, totally disconnected space every compact set lies in a
compact clopen set. -/
theorem exists_isCompact_isClopen_superset {K : Set X} (hK : IsCompact K) :
    ∃ L : Set X, IsCompact L ∧ IsClopen L ∧ K ⊆ L := by
  choose W hWc hW hxW _ using fun x : X =>
    exists_isCompact_isClopen_subset (isOpen_univ (X := X)) (mem_univ x)
  obtain ⟨t, -, ht⟩ := hK.elim_nhds_subcover W fun x _ => (hW x).isOpen.mem_nhds (hxW x)
  exact ⟨⋃ x ∈ t, W x, t.isCompact_biUnion fun x _ => hWc x,
    ⟨isClosed_biUnion_finset fun x _ => (hW x).isClosed, isOpen_biUnion fun x _ => (hW x).isOpen⟩,
    ht⟩

end Superset

section Embedding

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] [T2Space Y]
  {j : X → Y} (hj : IsOpenEmbedding j)

/-- Restriction along an open embedding of a test supported in its image. -/
def restrictAlong (f : SchwartzBruhat Y) (hf : support (f : Y → ℂ) ⊆ range j) :
    SchwartzBruhat X := by
  let := hj.isEmbedding.t2Space
  exact ⟨f ∘ j, f.locallyConstant.comp_continuous hj.continuous,
    HasCompactSupport.of_support_subset_isCompact (K := j ⁻¹' support (f : Y → ℂ))
      (hj.isEmbedding.isCompact_iff.2 (by
        rw [image_preimage_eq_inter_range, inter_eq_left.mpr hf]
        exact isCompact_support f))
      (by rfl)⟩

@[simp]
theorem restrictAlong_apply (f : SchwartzBruhat Y) (hf : support (f : Y → ℂ) ⊆ range j)
    (x : X) : restrictAlong hj f hf x = f (j x) := rfl

/-- Extending a restricted test recovers it. -/
theorem openEmbeddingTestExtension_restrictAlong (f : SchwartzBruhat Y)
    (hf : support (f : Y → ℂ) ⊆ range j) :
    openEmbeddingTestExtension hj (restrictAlong hj f hf) = f := by
  apply Hecke.TestFunction.ext
  intro y
  by_cases hy : y ∈ range j
  · obtain ⟨x, rfl⟩ := hy
    rw [openEmbeddingTestExtension_apply, restrictAlong_apply]
  · rw [openEmbeddingTestExtension_apply_of_not_mem hj _ hy]
    exact (notMem_support.mp fun h => hy (hf h)).symm

theorem support_restrictAlong_subset (f : SchwartzBruhat Y)
    (hf : support (f : Y → ℂ) ⊆ range j) {N : Set Y}
    (hN : support (f : Y → ℂ) ⊆ N) :
    support (restrictAlong hj f hf : X → ℂ) ⊆ j ⁻¹' N :=
  fun _ hx => hN hx

/-- The extension of a test supported in `j ⁻¹' N` is supported in `N`. -/
theorem support_openEmbeddingTestExtension_subset (f : SchwartzBruhat X) {N : Set Y}
    (hf : support (f : X → ℂ) ⊆ j ⁻¹' N) :
    support (openEmbeddingTestExtension hj f : Y → ℂ) ⊆ N := by
  intro y hy
  by_cases hyr : y ∈ range j
  · obtain ⟨x, rfl⟩ := hyr
    have hx : openEmbeddingTestExtension hj f (j x) ≠ 0 := hy
    rw [openEmbeddingTestExtension_apply] at hx
    exact hf hx
  · exact absurd (openEmbeddingTestExtension_apply_of_not_mem hj f hyr) hy

variable [MeasurableSpace X] [BorelSpace X] [MeasurableSpace Y] [BorelSpace Y]

/-- Integration against an extended test is integration against the pulled-back measure. -/
theorem integral_openEmbeddingTestExtension_mul (ν : Measure Y) (f : SchwartzBruhat X)
    (g : Y → ℂ) :
    (∫ y, openEmbeddingTestExtension hj f y * g y ∂ν) = ∫ x, f x * g (j x) ∂(ν.comap j) := by
  let e := hj.measurableEmbedding
  calc
    _ = ∫ y in range j, openEmbeddingTestExtension hj f y * g y ∂ν := by
      symm
      apply setIntegral_eq_integral_of_forall_compl_eq_zero
      intro y hy
      rw [openEmbeddingTestExtension_apply_of_not_mem hj f hy, zero_mul]
    _ = _ := by
      rw [← e.map_comap, e.integral_map]
      simp only [openEmbeddingTestExtension_apply]

/-- A local value pulls back along an open embedding. -/
theorem HasLocalValue.comp_openEmbeddingTestExtension {ν : Measure Y} {Θ : Distribution Y}
    {x : X} {c : ℂ} (h : HasLocalValue ν Θ (j x) c) :
    HasLocalValue (ν.comap j) (Θ.comp (openEmbeddingTestExtension hj)) x c := by
  obtain ⟨N, hN, hxN, hval⟩ := h
  refine ⟨j ⁻¹' N, hN.preimage hj.continuous, hxN, fun f hf => ?_⟩
  rw [LinearMap.comp_apply, hval _ (support_openEmbeddingTestExtension_subset hj f hf),
    integral_openEmbeddingTestExtension hj]

/-- A local value pushes forward along an open embedding. Suppose `Θ` agrees with `Θ'` through
extension along `j` on the tests supported in `j ⁻¹' C`, where `C` is open. If `Θ'` has the
local value `c` at `x` relative to `ν.comap j` and `j x ∈ C`, then `Θ` has the local value `c`
at `j x` relative to `ν`. -/
theorem hasLocalValue_of_openEmbeddingTestExtension {ν : Measure Y} {Θ : Distribution Y}
    {Θ' : Distribution X} {C : Set Y} (hC : IsOpen C)
    (hagree : ∀ f : SchwartzBruhat X, support (f : X → ℂ) ⊆ j ⁻¹' C →
      Θ (openEmbeddingTestExtension hj f) = Θ' f)
    {x : X} (hxC : j x ∈ C) {c : ℂ} (h : HasLocalValue (ν.comap j) Θ' x c) :
    HasLocalValue ν Θ (j x) c := by
  obtain ⟨N, hN, hxN, hval⟩ := h
  refine ⟨j '' N ∩ C, (hj.isOpenMap N hN).inter hC, ⟨⟨x, hxN, rfl⟩, hxC⟩, fun f hf => ?_⟩
  have hfr : support (f : Y → ℂ) ⊆ range j :=
    hf.trans (inter_subset_left.trans (image_subset_range _ _))
  let f' := restrictAlong hj f hfr
  have hf' : openEmbeddingTestExtension hj f' = f := openEmbeddingTestExtension_restrictAlong hj f hfr
  have hf'C : support (f' : X → ℂ) ⊆ j ⁻¹' C :=
    support_restrictAlong_subset hj f hfr (hf.trans inter_subset_right)
  have hf'N : support (f' : X → ℂ) ⊆ N := by
    intro x' hx'
    obtain ⟨x'', hx'', heq⟩ := (hf hx').1
    rw [← hj.injective heq]
    exact hx''
  rw [← hf', hagree f' hf'C, hval f' hf'N, integral_openEmbeddingTestExtension hj]

end Embedding

section Subtype

variable {X : Type*} [TopologicalSpace X] [T2Space X] {U : Set X} (hU : IsOpen U)

/-- Extension by zero from an open subset is extension along the inclusion. -/
theorem extendZero_eq_openEmbeddingTestExtension (f : SchwartzBruhat U) :
    SchwartzBruhat.extendZero hU f = openEmbeddingTestExtension hU.isOpenEmbedding_subtypeVal f := by
  apply Hecke.TestFunction.ext
  intro x
  by_cases hx : x ∈ U
  · rw [SchwartzBruhat.extendZero_apply_of_mem hU f hx]
    exact (openEmbeddingTestExtension_apply hU.isOpenEmbedding_subtypeVal f ⟨x, hx⟩).symm
  · have hxr : x ∉ range (Subtype.val : U → X) := by rwa [Subtype.range_coe]
    rw [SchwartzBruhat.extendZero_apply_of_not_mem hU f hx,
      openEmbeddingTestExtension_apply_of_not_mem _ f hxr]

variable [MeasurableSpace X] [BorelSpace X]

/-- The open-subset form of `hasLocalValue_of_openEmbeddingTestExtension`. -/
theorem hasLocalValue_of_extendZero {ν : Measure X} {Θ : Distribution X} {Θ' : Distribution U}
    {C : Set X} (hC : IsOpen C)
    (hagree : ∀ f : SchwartzBruhat U, support (f : U → ℂ) ⊆ Subtype.val ⁻¹' C →
      Θ (SchwartzBruhat.extendZero hU f) = Θ' f)
    {y : U} (hyC : (y : X) ∈ C) {c : ℂ} (h : HasLocalValue (ν.comap Subtype.val) Θ' y c) :
    HasLocalValue ν Θ y c :=
  hasLocalValue_of_openEmbeddingTestExtension hU.isOpenEmbedding_subtypeVal hC
    (fun f hf => by rw [← extendZero_eq_openEmbeddingTestExtension hU]; exact hagree f hf) hyC h

end Subtype

section Pushforward

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
  [MeasurableSpace X] [BorelSpace X] [MeasurableSpace Y] [BorelSpace Y]
  [T2Space X] [LocallyCompactSpace X] [TotallyDisconnectedSpace X]
  [T2Space Y] [LocallyCompactSpace Y] [TotallyDisconnectedSpace Y] [SecondCountableTopology Y]
  {μ : Measure X} [IsFiniteMeasureOnCompacts μ] [μ.IsOpenPosMeasure]
  {ν : Measure Y} [IsFiniteMeasureOnCompacts ν] [ν.IsOpenPosMeasure]
  {p : X → Y} {P : SchwartzBruhat X →ₗ[ℂ] SchwartzBruhat Y}

/-- A map carrying a test pushforward is open at every point. -/
theorem image_mem_nhds_of_isTestPushforward (hP : SchwartzBruhat.IsTestPushforward μ ν p P)
    (hp : Continuous p) {O : Set X} (hO : IsOpen O) {x : X} (hx : x ∈ O) :
    p '' O ∈ 𝓝 (p x) := by
  obtain ⟨K, hKc, hK, hxK, hKO⟩ := exists_isCompact_isClopen_subset hO hx
  let φ := characteristic hK hKc
  obtain ⟨r, hr, hm⟩ := hP.exists_compactClopenDensity hp hK hKc
  let a := P φ (p x)
  let V : Set Y := {y | P φ y = a}
  have hV : IsOpen V := (P φ).locallyConstant.isOpen_fiber a
  have ha : a ≠ 0 := by
    intro ha
    have hv0 : (μ.restrict K).map p V = 0 := by
      rw [hm, withDensity_apply _ hV.measurableSet]
      apply setLIntegral_eq_zero hV.measurableSet
      intro y hy
      have h := (hr y).symm.trans (hy.trans ha)
      simpa using h
    rw [Measure.map_apply hp.measurable hV.measurableSet,
      Measure.restrict_apply (hp.measurable hV.measurableSet)] at hv0
    exact (hV.preimage hp).inter hK.2 |>.measure_pos μ ⟨x, rfl, hxK⟩ |>.ne' hv0
  refine Filter.mem_of_superset (hV.mem_nhds rfl) fun y hy => ?_
  have hy' : P φ y ≠ 0 := by
    change P φ y = a at hy
    rw [hy]
    exact ha
  obtain ⟨z, hz, rfl⟩ := hP.support_apply_subset hp φ hy'
  rw [show φ = characteristic hK hKc from rfl, support_characteristic] at hz
  exact ⟨z, hKO hz, rfl⟩

end Pushforward

section Tensor

variable {X₁ X₂ Y : Type*} [TopologicalSpace X₁] [TopologicalSpace X₂] [TopologicalSpace Y]
  [MeasurableSpace X₁] [BorelSpace X₁] [MeasurableSpace X₂]
  [MeasurableSpace Y] [BorelSpace Y]
  [T2Space X₁] [LocallyCompactSpace X₁] [TotallyDisconnectedSpace X₁] [T2Space X₂]
  [T2Space Y] [LocallyCompactSpace Y] [TotallyDisconnectedSpace Y]
  {μ₁ : Measure X₁} [IsFiniteMeasureOnCompacts μ₁] [μ₁.IsOpenPosMeasure] [SFinite μ₁]
  {μ₂ : Measure X₂} [SFinite μ₂]
  {ν : Measure Y} [IsFiniteMeasureOnCompacts ν] [ν.IsOpenPosMeasure]

/-- A local value descends through a test pushforward to the second tensor factor. Suppose
`D ∘ P = μ₁ ⊗ T`, where `P` is a test pushforward along `q`. If `D` has the local value `c` at
`q z`, then `T` has the local value `c` at `z.2`. -/
theorem hasLocalValue_of_tensor {q : X₁ × X₂ → Y} (hq : Continuous q)
    {P : SchwartzBruhat (X₁ × X₂) →ₗ[ℂ] SchwartzBruhat Y}
    (hP : SchwartzBruhat.IsTestPushforward (μ₁.prod μ₂) ν q P)
    {D : Distribution Y} {T : Distribution X₂}
    (hD : D.comp P = Distribution.tensor (Distribution.ofMeasure μ₁) T)
    {z : X₁ × X₂} {c : ℂ} (h : HasLocalValue ν D (q z) c) :
    HasLocalValue μ₂ T z.2 c := by
  obtain ⟨N, hN, hzN, hval⟩ := h
  obtain ⟨u, v, hu, hzu, hv, hzv, huv⟩ :=
    mem_nhds_prod_iff'.mp ((hN.preimage hq).mem_nhds (show z ∈ q ⁻¹' N from hzN))
  obtain ⟨K₁, hK₁c, hK₁, hzK₁, hK₁u⟩ := exists_isCompact_isClopen_subset hu hzu
  refine ⟨v, hv, hzv, fun f hf => ?_⟩
  let χ := characteristic hK₁ hK₁c
  let φ := SchwartzBruhat.tensor χ f
  have hφ (x : X₁ × X₂) (hx : φ x ≠ 0) : x.1 ∈ K₁ ∧ x.2 ∈ v := by
    have hx' : χ x.1 * f x.2 ≠ 0 := hx
    refine ⟨?_, hf (right_ne_zero_of_mul hx')⟩
    have h1 := left_ne_zero_of_mul hx'
    rwa [← support_characteristic hK₁ hK₁c]
  have hφN : support (φ : X₁ × X₂ → ℂ) ⊆ q ⁻¹' N := fun x hx =>
    huv ⟨hK₁u (hφ x hx).1, (hφ x hx).2⟩
  have hPN : support (P φ : Y → ℂ) ⊆ N :=
    (hP.support_apply_subset hq φ).trans (image_subset_iff.mpr hφN)
  obtain ⟨L, hLc, hL, hsubL⟩ :=
    exists_isCompact_isClopen_superset (φ.hasCompactSupport.image hq)
  have hint : (∫ y, P φ y ∂ν) = ∫ x, φ x ∂(μ₁.prod μ₂) := by
    have h := hP φ (characteristic hL hLc)
    have hleft : (fun y => P φ y * characteristic hL hLc y) = fun y => P φ y := by
      funext y
      by_cases hy : P φ y = 0
      · simp [hy]
      · obtain ⟨x, hx, hxy⟩ := hP.support_apply_subset hq φ hy
        have hyL : y ∈ L := hsubL ⟨x, subset_tsupport _ hx, hxy⟩
        simp [characteristic_apply, hyL]
    have hright : (fun x => φ x * characteristic hL hLc (q x)) = fun x => φ x := by
      funext x
      by_cases hx : φ x = 0
      · simp [hx]
      · have hxL : q x ∈ L := hsubL ⟨x, subset_tsupport _ hx, rfl⟩
        simp [characteristic_apply, hxL]
    rw [hleft, hright] at h
    exact h
  have hD' := congrArg (fun Φ : Distribution (X₁ × X₂) => Φ φ) hD
  simp only [LinearMap.comp_apply] at hD'
  rw [hval (P φ) hPN, hint, Distribution.tensor_apply_tensor, Distribution.ofMeasure_apply] at hD'
  have hprod : (∫ x, φ x ∂(μ₁.prod μ₂)) = (∫ x, χ x ∂μ₁) * ∫ y, f y ∂μ₂ :=
    integral_prod_mul (μ := μ₁) (ν := μ₂) (fun x => χ x) (fun y => f y)
  have hχ : (∫ x, χ x ∂μ₁) ≠ 0 :=
    Distribution.RenardHaar.ofMeasure_characteristic_ne_zero μ₁ hK₁ hK₁c ⟨z.1, hzK₁⟩
  rw [hprod] at hD'
  apply mul_left_cancel₀ hχ
  rw [← hD']
  ring

end Tensor

section Character

variable {G H : Type*} [Group G] [Group H] [TopologicalSpace G] [TopologicalSpace H]
  [IsTopologicalGroup G] [IsTopologicalGroup H] [T2Space G] [T2Space H]
  [LocallyCompactSpace G] [LocallyCompactSpace H]
  [TotallyDisconnectedSpace G] [TotallyDisconnectedSpace H]
  {V : Type*} [AddCommGroup V] [Module ℂ V]

/-- On the tests extended from an open subgroup, the character of `π` is the character of its
restriction, for the restricted Haar measure. -/
theorem character_distribution_openEmbeddingTestExtension [MeasurableSpace G] [BorelSpace G]
    [MeasurableSpace H] [BorelSpace H] (i : G →* H) (hi : IsOpenEmbedding i)
    (ν : Measure H) [IsFiniteMeasureOnCompacts ν] [ν.IsMulLeftInvariant]
    [IsFiniteMeasureOnCompacts (ν.comap i)] [(ν.comap i).IsMulLeftInvariant]
    (π : Representation ℂ H V) (hπ : IsAdmissible π) (hρ : IsAdmissible (π.comp i))
    (f : SchwartzBruhat G) :
    Character.distribution ν π hπ (openEmbeddingTestExtension hi f) =
      Character.distribution (ν.comap i) (π.comp i) hρ f := by
  have hact : Hecke.integratedAction ν π hπ.1 (openEmbeddingTestExtension hi f) =
      Hecke.integratedAction (ν.comap i) (π.comp i) hρ.1 f := by
    apply LinearMap.ext
    intro v
    rw [← sub_eq_zero, ← Module.forall_dual_apply_eq_zero_iff ℂ]
    intro a
    rw [map_sub, sub_eq_zero, Hecke.integratedAction_dual, Hecke.integratedAction_dual,
      integral_openEmbeddingTestExtension_mul hi]
    rfl
  rw [Character.distribution_apply, Character.distribution_apply]
  exact congrArg FiniteRankEnd.trace (Subtype.ext hact)

/-- A character value of the restriction of `π` to an open subgroup is a local value of the
character distribution of `π` at the image point, for every Haar measure on the ambient group. -/
theorem HasCharacterValue.hasLocalValue_of_openEmbedding [MeasurableSpace H] [BorelSpace H]
    (i : G →* H) (hi : IsOpenEmbedding i) (π : Representation ℂ H V) (hπ : IsAdmissible π)
    (hρ : IsAdmissible (π.comp i)) {g : G} {c : ℂ} (h : HasCharacterValue (π.comp i) hρ g c)
    (ν : Measure H) [ν.IsHaarMeasure] :
    HasLocalValue ν (Character.distribution ν π hπ) (i g) c := by
  let _ : MeasurableSpace G := borel G
  have _ : BorelSpace G := ⟨rfl⟩
  have _ : (ν.comap i).IsHaarMeasure := IsHaarMeasure.comap (mH := inferInstance) _ hi
  exact hasLocalValue_of_openEmbeddingTestExtension hi isOpen_univ
    (fun f _ => character_distribution_openEmbeddingTestExtension i hi ν π hπ hρ f)
    (mem_univ _) (h (ν.comap i))

end Character

end Langlands.BaseChange.CompactCharacterBound
