import Langlands.HarmonicAnalysis.UnitConjugation.CharacteristicHoweRestriction
import Langlands.HarmonicAnalysis.UnitConjugation.SubgroupCharacteristicConicFinitenessStatement

/-!
# Conic restriction for distributions invariant under a subgroup of units

Let `A` be a finite-dimensional ultrametric normed algebra over a complete ultrametric field `F`
and `Γ` a subgroup of `Aˣ`. A distribution on `A` invariant under conjugation by `Γ` whose
values at the indicators of large cosets outside a characteristic cone vanish agrees, on the
tests invariant under a larger compact open lattice, with a `Γ`-invariant distribution supported
in the closure of the conjugation saturation of a compact set
(`subgroupCharacteristicHoweRestriction`). This is the Library's
`characteristicHoweRestriction`, whose proof only uses conjugation by the units under which the
distribution is invariant, with `SubgroupCharacteristicConicFiniteness Γ F` in place of
`CharacteristicConicFiniteness F`. See the paired Markdown.
-/

noncomputable section

namespace Langlands.HarmonicAnalysis.UnitConjugation

open Set Function Filter Metric Submodule _root_.Topology
open scoped NNReal
open Hecke.TestFunction (pullback)

section Dual

/-- In a finite-dimensional space of linear forms, a sequence that eventually agrees with a
given form at every vector agrees with it at some index. -/
theorem exists_eq_of_eventually_eval_eq_of_finiteDimensional {V : Type*} [AddCommGroup V]
    [Module ℂ V] (W : Submodule ℂ (Module.Dual ℂ V)) [FiniteDimensional ℂ W]
    (a : W) (b : ℕ → W) (h : ∀ v : V, ∀ᶠ n in atTop, (b n).val v = a.val v) : ∃ n, b n = a := by
  let E (v : V) : Module.Dual ℂ W := (Module.Dual.eval ℂ V v).comp W.subtype
  obtain ⟨I, hI, _, hspan, _⟩ := Submodule.exists_finset_span_eq_linearIndepOn ℂ (range E)
  have h' (e : Module.Dual ℂ W) (he : e ∈ I) : ∀ᶠ n in atTop, e (b n) = e a := by
    obtain ⟨v, rfl⟩ := hI he
    exact h v
  obtain ⟨n, hn⟩ := ((Filter.eventually_all_finset I).2 h').exists
  refine ⟨n, Subtype.ext (LinearMap.ext fun v => ?_)⟩
  let c : Module.Dual ℂ (Module.Dual ℂ W) := Module.Dual.eval ℂ W (b n - a)
  have H : Submodule.span ℂ (I : Set (Module.Dual ℂ W)) ≤ LinearMap.ker c := by
    apply Submodule.span_le.mpr
    intro e he
    change e (b n - a) = 0
    rw [map_sub, hn e he, sub_self]
  have hv := H (show E v ∈ Submodule.span ℂ (I : Set (Module.Dual ℂ W)) from by
    rw [hspan]
    exact Submodule.subset_span ⟨v, rfl⟩)
  change E v (b n - a) = 0 at hv
  rw [map_sub] at hv
  exact sub_eq_zero.mp hv

end Dual

section Cutoffs

variable {A : Type*} [Ring A] [TopologicalSpace A] [IsTopologicalRing A]
  (Γ : Subgroup Aˣ) (L : AddSubgroup A) (hLo : IsOpen (L : Set A)) (hLc : IsCompact (L : Set A))

/-- The cutoff argument for `Γ`-invariant distributions: if the restrictions to `L`-invariant
tests of the `Γ`-invariant distributions vanishing at the cosets of `L` centred in `B` form a
finite-dimensional space, and `U n` is an exhaustion of `A` by `Γ`-stable clopen sets, each in
the closure of the conjugation saturation of a compact set and each a union of cosets `x + L`
for `x ∈ B`, then every such distribution agrees on `L`-invariant tests with a `Γ`-invariant
distribution supported in the closure of the saturation of a compact set. -/
theorem subgroupHoweRestrictionFromCutoffs (B : Set A)
    (hfin : FiniteDimensional ℂ
      ((subgroupVanishingOnLatticeCosets Γ L hLo hLc B).map (restrictToLatticeTests L)))
    (U : ℕ → Set A) (hU : ∀ n, IsClopen (U n))
    (hInv : ∀ n, ∀ u ∈ Γ, ∀ x, x ∈ U n ↔ conjugationHomeomorph u x ∈ U n)
    (hSaturation : ∀ n, ∃ ω : Set A, IsCompact ω ∧ U n ⊆ closure (conjugationSaturation ω))
    (hExhaust : ∀ K : Set A, IsCompact K → ∀ᶠ n in atTop, K ⊆ U n)
    (hCoset : ∀ n x, x ∈ B → ∀ y ∈ Homeomorph.addLeft x '' (L : Set A), y ∈ U n ↔ x ∈ U n)
    (T : Distribution A) (hT : T ∈ subgroupVanishingOnLatticeCosets Γ L hLo hLc B) :
    ∃ (ω : Set A) (T' : Distribution A), IsCompact ω ∧ T' ∈ subgroupInvariantSupportedIn Γ ω ∧
      restrictToLatticeTests L T' = restrictToLatticeTests L T := by
  classical
  let J := subgroupVanishingOnLatticeCosets Γ L hLo hLc B
  let j := restrictToLatticeTests L
  let χ (n : ℕ) : LocallyConstant A ℂ := LocallyConstant.charFn ℂ (hU n)
  let T' (n : ℕ) : Distribution A := T.comp (Distribution.multiplyTest (χ n))
  obtain ⟨hTI, hTV⟩ := (mem_subgroupVanishingOnLatticeCosets Γ L hLo hLc B T).1 hT
  have hχ (n : ℕ) (u : Aˣ) (hu : u ∈ Γ) (x : A) : χ n (conjugationHomeomorph u x) = χ n x := by
    by_cases hx : x ∈ U n
    · simp only [χ, (LocallyConstant.charFn_eq_one _ _ _).2 hx,
        (LocallyConstant.charFn_eq_one _ _ _).2 ((hInv n u hu x).1 hx)]
    · simp only [χ, (LocallyConstant.charFn_eq_zero _ _ _).2 hx,
        (LocallyConstant.charFn_eq_zero _ _ _).2 ((hInv n u hu x).not.1 hx)]
  have hT'I (n : ℕ) : IsSubgroupConjugationInvariant Γ (T' n) := by
    rw [isSubgroupConjugationInvariant_iff] at hTI ⊢
    intro u hu f
    change T (Distribution.multiplyTest (χ n) (pullback (conjugationHomeomorph u) f)) = _
    rw [show Distribution.multiplyTest (χ n) (pullback (conjugationHomeomorph u) f) =
        pullback (conjugationHomeomorph u) (Distribution.multiplyTest (χ n) f) by
      ext x
      simp only [Distribution.multiplyTest_apply, Hecke.TestFunction.pullback_apply, hχ n u hu]]
    exact hTI u hu _
  have hT' (n : ℕ) : T' n ∈ J := by
    refine (mem_subgroupVanishingOnLatticeCosets Γ L hLo hLc B _).2 ⟨hT'I n, fun x hx => ?_⟩
    let f := latticeCosetTest L hLo hLc x
    have ch : Distribution.multiplyTest (χ n) f = χ n x • f := by
      apply Hecke.TestFunction.ext
      intro y
      change χ n y * f y = χ n x * f y
      by_cases hy : y ∈ Homeomorph.addLeft x '' (L : Set A)
      · rcases (hCoset n x hx y hy) with ⟨hyx, hxy⟩
        by_cases h : x ∈ U n
        · simp only [χ, (LocallyConstant.charFn_eq_one _ _ _).2 h,
            (LocallyConstant.charFn_eq_one _ _ _).2 (hxy h)]
        · simp only [χ, (LocallyConstant.charFn_eq_zero _ _ _).2 h,
            (LocallyConstant.charFn_eq_zero _ _ _).2 (fun hy' => h (hyx hy'))]
      · have hf : f y = 0 := by
          unfold f latticeCosetTest
          rw [Hecke.TestFunction.characteristic_apply, indicator_of_notMem hy]
        simp only [hf, mul_zero]
    change T (Distribution.multiplyTest (χ n) f) = 0
    rw [ch, map_smul, show T f = 0 from hTV x hx, smul_zero]
  let W := J.map j
  let : FiniteDimensional ℂ W := hfin
  let a : W := ⟨j T, ⟨T, hT, rfl⟩⟩
  let b (n : ℕ) : W := ⟨j (T' n), ⟨T' n, hT' n, rfl⟩⟩
  have hEval (f : latticeInvariantTests L) : ∀ᶠ n in atTop, (b n).val f = a.val f := by
    filter_upwards [hExhaust _ f.val.hasCompactSupport] with n hn
    change T (Distribution.multiplyTest (χ n) f.val) = T f.val
    congr 1
    apply Hecke.TestFunction.ext
    intro x
    rw [Distribution.multiplyTest_apply]
    by_cases hx : f.val x = 0
    · simp only [hx, mul_zero]
    · have hm := hn (subset_closure (show x ∈ support (f.val : A → ℂ) from hx))
      simp only [χ, (LocallyConstant.charFn_eq_one _ _ _).2 hm, one_mul]
  obtain ⟨n, hn⟩ := exists_eq_of_eventually_eval_eq_of_finiteDimensional
    (V := ↥(latticeInvariantTests L)) W a b hEval
  obtain ⟨ω, hω, hUω⟩ := hSaturation n
  refine ⟨ω, T' n, hω, (mem_subgroupInvariantSupportedIn_iff Γ ω _).2 ⟨hT'I n, ?_⟩,
    congrArg Subtype.val hn⟩
  intro f hf
  change T (Distribution.multiplyTest (χ n) f) = 0
  suffices h : Distribution.multiplyTest (χ n) f = 0 by rw [h, map_zero]
  apply Hecke.TestFunction.ext
  intro x
  rw [Distribution.multiplyTest_apply]
  by_cases hx : x ∈ U n
  · rw [hf x (hUω hx), mul_zero, Submodule.coe_zero, Pi.zero_apply]
  · simp only [χ, (LocallyConstant.charFn_eq_zero _ _ _).2 hx, zero_mul, Submodule.coe_zero,
      Pi.zero_apply]

end Cutoffs

section Sublevels

variable {F A : Type*} [NontriviallyNormedField F] [NormedRing A] [NormedAlgebra F A]
  [FiniteDimensional F A] [CompleteSpace F] [IsUltrametricDist F]

omit [IsUltrametricDist F] in
theorem continuous_characteristicSize_real :
    Continuous (fun x : A => (characteristicSize F x : ℝ)) :=
  continuous_subtype_val.comp continuous_characteristicSize

/-- The characteristic sublevels are clopen. -/
theorem characteristicSublevel_isClopen (n : ℕ) :
    IsClopen (characteristicSublevel (A := A) F n) := by
  refine ⟨isClosed_le (continuous_characteristicSize_real (A := A) (F := F)) continuous_const, ?_⟩
  rw [isOpen_iff_mem_nhds]
  intro x hx
  by_cases h0 : characteristicSize F x = 0
  · have hOpen : IsOpen {y : A | (characteristicSize F y : ℝ) < (n : ℝ) + 1} :=
      isOpen_lt continuous_characteristicSize_real continuous_const
    exact mem_of_superset (hOpen.mem_nhds (show (characteristicSize F x : ℝ) < (n : ℝ) + 1 by
      rw [h0, NNReal.coe_zero]; positivity)) fun y hy =>
      (show (characteristicSize F y : ℝ) < (n : ℝ) + 1 from hy).le
  · filter_upwards [(characteristicSize_spec (F := F) (A := A)).2 x (pos_iff_ne_zero.mpr h0)]
      with y hy
    change (characteristicSize F y : ℝ) ≤ _
    rw [hy]
    exact hx

omit [IsUltrametricDist F] in
/-- Every compact set lies in all sufficiently large characteristic sublevels. -/
theorem characteristicSublevel_eventually_subset {K : Set A} (hK : IsCompact K) :
    ∀ᶠ n in atTop, K ⊆ characteristicSublevel (A := A) F n := by
  obtain ⟨B, hB⟩ :=
    hK.exists_bound_of_continuousOn (continuous_characteristicSize_real (A := A) (F := F)).continuousOn
  obtain ⟨m, hm⟩ := exists_nat_gt B
  filter_upwards [eventually_ge_atTop m] with n hn
  intro x hx
  have hle : (characteristicSize F x : ℝ) ≤ B := by
    have h := hB x hx
    rwa [Real.norm_eq_abs, abs_of_nonneg (NNReal.coe_nonneg _)] at h
  exact hle.trans ((hm.le.trans (by exact_mod_cast hn : (m : ℝ) ≤ n)).trans
    (le_add_of_nonneg_right zero_le_one))

omit [CompleteSpace F] [IsUltrametricDist F] in
/-- If the unit characteristic sublevel lies in the conjugation saturation of a compact set,
so does every characteristic sublevel, up to closure. -/
theorem characteristicSublevel_subset_closure_saturation
    (hUnit : ∃ ω : Set A, IsCompact ω ∧ {x | characteristicSize F x ≤ 1} ⊆ conjugationSaturation ω)
    (n : ℕ) : ∃ ω : Set A, IsCompact ω ∧
      characteristicSublevel F n ⊆ closure (conjugationSaturation ω) := by
  obtain ⟨K, hK, hSmall⟩ := hUnit
  have hR : 0 < (n : ℝ) + 1 := by positivity
  obtain ⟨a, ha, haR⟩ := NormedField.exists_norm_lt F (one_div_pos.mpr hR)
  have ha₀ : a ≠ 0 := norm_pos_iff.mp ha
  refine ⟨(fun x : A => a⁻¹ • x) '' K, hK.image (continuous_id.const_smul a⁻¹),
    fun x hx => subset_closure ?_⟩
  have hBound : characteristicSize F (a • x) ≤ 1 := by
    rw [← NNReal.coe_le_coe, NNReal.coe_one, characteristicSize_smul, NNReal.coe_mul, coe_nnnorm]
    have haN := (lt_div_iff₀ hR).mp haR
    exact ((mul_le_mul_of_nonneg_left hx (norm_nonneg _)).trans haN.le)
  obtain ⟨g, y, hy, hgy⟩ := mem_conjugationSaturation_iff.mp (hSmall hBound)
  refine mem_conjugationSaturation_iff.mpr ⟨g, a⁻¹ • y, ⟨y, hy, rfl⟩, ?_⟩
  rw [mul_smul_comm, smul_mul_assoc, hgy, smul_smul, inv_mul_cancel₀ ha₀, one_smul]

variable [ProperSpace A] [IsUltrametricDist A]

/-- The characteristic sublevels give the cutoff argument for `Γ`-invariant distributions,
once the restriction space is finite-dimensional and the unit sublevel has compact conjugacy
containment. This is the Library's `characteristicExhaustion` with invariance under `Γ`. -/
theorem subgroupCharacteristicExhaustion (Γ : Subgroup Aˣ) (d : F) (δ : ℝ)
    (hUnit : ∃ ω : Set A, IsCompact ω ∧ {x | characteristicSize F x ≤ 1} ⊆ conjugationSaturation ω)
    (hd : 1 < ‖d‖) (hδ : 0 < δ) (L : AddSubgroup A) (hLo : IsOpen (L : Set A))
    (hLc : IsCompact (L : Set A)) :
    ∃ b > (0 : ℝ), ∀ (t : ℝ), b ≤ t →
      let B := {x : A | t < ‖x‖ ∧ x ∉ characteristicCone F δ}
      FiniteDimensional ℂ
        ((subgroupVanishingOnLatticeCosets Γ L hLo hLc B).map (restrictToLatticeTests L)) →
      ∀ T ∈ subgroupVanishingOnLatticeCosets Γ L hLo hLc B,
        ∃ (ω : Set A) (T' : Distribution A), IsCompact ω ∧ T' ∈ subgroupInvariantSupportedIn Γ ω ∧
          restrictToLatticeTests L T' = restrictToLatticeTests L T := by
  obtain ⟨b, hb, hConst⟩ := largeCharacteristicCoset (A := A) d δ hd hδ L hLc
  refine ⟨b, hb, fun t ht hFin => ?_⟩
  let B := {x : A | t < ‖x‖ ∧ x ∉ characteristicCone F δ}
  have hInv (n : ℕ) (u : Aˣ) (_ : u ∈ Γ) (x : A) : x ∈ characteristicSublevel F n ↔
      conjugationHomeomorph u x ∈ characteristicSublevel F n := by
    change (characteristicSize F x : ℝ) ≤ _ ↔
      (characteristicSize F (conjugationHomeomorph u x) : ℝ) ≤ _
    rw [characteristicSize_conjugation]
  have hCoset : ∀ n x, x ∈ B → ∀ y ∈ Homeomorph.addLeft x '' (L : Set A),
      y ∈ characteristicSublevel F n ↔ x ∈ characteristicSublevel F n := by
    rintro n x ⟨hx, hxC⟩ _ ⟨l, hl, rfl⟩
    have hEq := (hConst x (ht.trans_lt hx) hxC l hl).2
    change (characteristicSize F (x + l) : ℝ) ≤ _ ↔ _
    rw [hEq]
    rfl
  exact fun T hT => subgroupHoweRestrictionFromCutoffs Γ L hLo hLc B hFin
    (characteristicSublevel F) characteristicSublevel_isClopen hInv
    (characteristicSublevel_subset_closure_saturation hUnit)
    (fun _ hK => characteristicSublevel_eventually_subset hK) hCoset T hT

end Sublevels

section Cosets

variable {A : Type*} [AddCommGroup A] [TopologicalSpace A] [IsTopologicalAddGroup A]

/-- A distribution vanishing at the indicators of all cosets of `L` inside a coset `x + M` of a
larger compact open subgroup `M` vanishes at the indicator of `x + M`. -/
theorem latticeCosetTest_eq_zero_of_le {L M : AddSubgroup A} (hLM : L ≤ M)
    (hLo : IsOpen (L : Set A)) (hLc : IsCompact (L : Set A))
    (hMo : IsOpen (M : Set A)) (hMc : IsCompact (M : Set A))
    (T : Distribution A) (x : A) (hT : ∀ l ∈ M, T (latticeCosetTest L hLo hLc (x + l)) = 0) :
    T (latticeCosetTest M hMo hMc x) = 0 := by
  classical
  let gx := latticeCosetTest M hMo hMc x
  let χ : LocallyConstant A ℂ := ⟨gx, gx.locallyConstant⟩
  let m := Distribution.multiplyTest χ
  let W := LinearMap.ker (T.comp m)
  let π := QuotientAddGroup.mk' L
  let Q := QuotientAddGroup.mk' M
  have hQM {y z : A} (hyz : π z = π y) : Q z = Q y := by
    obtain ⟨l, hl, rfl⟩ := (QuotientAddGroup.mk'_eq_mk' L).mp hyz.symm
    exact ((QuotientAddGroup.mk'_eq_mk' M).mpr ⟨l, hLM hl, rfl⟩).symm
  have hScale (y : A) :
      m (latticeCosetTest L hLo hLc y) = χ y • latticeCosetTest L hLo hLc y := by
    apply Hecke.TestFunction.ext
    intro z
    rw [Distribution.multiplyTest_apply]
    change χ z * latticeCosetTest L hLo hLc y z = χ y * latticeCosetTest L hLo hLc y z
    rw [latticeCosetTest_apply]
    by_cases hz : π z = π y
    · have h := hQM hz
      have hχ : χ z = χ y := by
        change gx z = gx y
        simp only [gx, latticeCosetTest_apply, show QuotientAddGroup.mk' M = Q from rfl, h]
      rw [hχ]
    · simp only [show QuotientAddGroup.mk' L = π from rfl, ite_eq_right hz, mul_zero]
  have hKer : latticeInvariantTests L ≤ W := by
    rw [← latticeCosetSpan L hLo hLc]
    apply Submodule.span_le.mpr
    rintro _ ⟨y, rfl⟩
    change T (m (latticeCosetTest L hLo hLc y)) = 0
    rw [hScale, map_smul]
    by_cases hy : Q y = Q x
    · obtain ⟨l, hl, rfl⟩ := (QuotientAddGroup.mk'_eq_mk' M).mp hy.symm
      rw [hT l hl, smul_zero]
    · have h : χ y = 0 := by
        change gx y = 0
        simp only [gx, latticeCosetTest_apply, show QuotientAddGroup.mk' M = Q from rfl,
          ite_eq_right hy]
      rw [h, zero_smul]
  have hG : gx ∈ latticeInvariantTests L :=
    fun l hl z => latticeCosetTest_mem M hMo hMc x l (hLM hl) z
  have hM : m gx = gx := by
    apply Hecke.TestFunction.ext
    intro z
    rw [Distribution.multiplyTest_apply]
    change gx z * gx z = gx z
    dsimp only [gx]
    rw [latticeCosetTest_apply]
    split_ifs <;> simp
  have h := hKer hG
  change T (m gx) = 0 at h
  rwa [hM] at h

end Cosets

section Restriction

variable {F A : Type*} [NontriviallyNormedField F] [NormedRing A] [NormedAlgebra F A]
  [FiniteDimensional F A] [CompleteSpace F] [IsUltrametricDist F]
  [ProperSpace A] [IsUltrametricDist A]

/-- A distribution invariant under conjugation by `Γ` with large-centre vanishing outside the
characteristic cone agrees, on the tests invariant under an enlarged lattice, with a
`Γ`-invariant distribution supported in the closure of the conjugation saturation of a compact
set. -/
def SubgroupCharacteristicHoweRestrictionStatement
    {F A : Type*} [NontriviallyNormedField F] [NormedRing A] [NormedAlgebra F A]
    [FiniteDimensional F A] [CompleteSpace F] [IsUltrametricDist F] [ProperSpace A]
    [IsUltrametricDist A] (Γ : Subgroup Aˣ) (d : F) : Prop :=
  (∃ ω : Set A, IsCompact ω ∧ {x | characteristicSize F x ≤ 1} ⊆ conjugationSaturation ω) →
  SubgroupCharacteristicConicFiniteness Γ F → 1 < ‖d‖ →
  ∃ δ > (0 : ℝ), ∀ (L : AddSubgroup A) (hLo : IsOpen (L : Set A)) (hLc : IsCompact (L : Set A)),
    ∀ T : Distribution A, IsSubgroupConjugationInvariant Γ T →
      (∃ b > (0 : ℝ), ∀ x : A, b < ‖x‖ → x ∉ characteristicCone F δ →
        T (latticeCosetTest L hLo hLc x) = 0) →
      ∃ (M : AddSubgroup A) (_ : IsOpen (M : Set A)) (_ : IsCompact (M : Set A)), L ≤ M ∧
        ∃ (ω : Set A) (T' : Distribution A), IsCompact ω ∧ T' ∈ subgroupInvariantSupportedIn Γ ω ∧
          restrictToLatticeTests M T' = restrictToLatticeTests M T

set_option maxHeartbeats 1900000 in
theorem subgroupCharacteristicHoweRestriction (Γ : Subgroup Aˣ) (d : F) :
    SubgroupCharacteristicHoweRestrictionStatement (F := F) Γ d := by
  intro hUnit hFiniteness hd
  obtain ⟨δ, hδ, hEnlarge⟩ := hFiniteness
  refine ⟨δ, hδ, fun L hLo hLc T hInv hVan => ?_⟩
  obtain ⟨M, hMo, hMc, hLM, hFin⟩ := hEnlarge L hLo hLc
  obtain ⟨b₀, hb₀, h₀⟩ := hVan
  obtain ⟨b₁, _, hConst⟩ := largeCharacteristicCoset (A := A) d δ hd hδ M hMc
  obtain ⟨b₂, _, hCut⟩ := subgroupCharacteristicExhaustion (A := A) Γ d δ hUnit hd hδ M hMo hMc
  let b := max b₀ (max b₁ b₂)
  have hb : 0 < b := hb₀.trans_le (le_max_left _ _)
  let B := {x : A | b < ‖x‖ ∧ x ∉ characteristicCone F δ}
  have hTVan : T ∈ subgroupVanishingOnLatticeCosets Γ M hMo hMc B := by
    apply (mem_subgroupVanishingOnLatticeCosets Γ M hMo hMc B T).mpr
    refine ⟨hInv, fun x hx => latticeCosetTest_eq_zero_of_le hLM hLo hLc hMo hMc T x ?_⟩
    intro l hl
    obtain ⟨hnorm, hφ⟩ :=
      hConst x (((le_max_left _ _).trans (le_max_right _ _)).trans_lt hx.1) hx.2 l hl
    apply h₀ (x + l)
    · rw [hnorm]
      exact (le_max_left _ _).trans_lt hx.1
    · change ¬ (characteristicSize F (x + l) : ℝ) < δ * ‖x + l‖
      rw [hφ, hnorm]
      exact hx.2
  exact ⟨M, hMo, hMc, hLM,
    hCut b ((le_max_right _ _).trans (le_max_right _ _)) (hFin b hb) T hTVan⟩

end Restriction

end Langlands.HarmonicAnalysis.UnitConjugation
