import Langlands.Covering.KazhdanPatterson.KPNormalizedFlatLengthAdditive
import Langlands.Covering.KazhdanPatterson.KPNormalizedFlatCocycleIdentityTheorem

/-! # Increasing adjacent steps of the normalized flat-value cocycle -/

noncomputable section

open Filter MeasureTheory NumberField Set Topology
open scoped Classical

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 256

namespace Langlands.KazhdanPatterson

open Langlands.Covering.GenuineAutomorphic Langlands.GeneralLinear Langlands.Global
open NormalizedIntertwiningOperator
open NormalizedTwoCocycle.Extension (projection)

private abbrev sourceStrip (n : ℕ) {r : ℕ} (l : Fin r → ℝ) : Set (Fin r → ℂ) :=
  {ν | ∀ k m : Fin r, k < m → (n : ℝ) * ((l m + (ν m).re) - (l k + (ν k).re)) < 1}

private abbrev conjugateStrip (n : ℕ) {r : ℕ} (l : Fin r → ℝ) (b : Equiv.Perm (Fin r)) :
    Set (Fin r → ℂ) :=
  kpWeylParameter b ⁻¹' sourceStrip n (fun k => l (b⁻¹ k))

private theorem inversionCount_mul_adjacentSwap_of_lt {r : ℕ} (a : Equiv.Perm (Fin r))
    {i j : Fin r} (hij : j.val = i.val + 1) (ha : a i < a j) :
    permutationInversionCount r (a * Equiv.swap i j) =
      permutationInversionCount r a + permutationInversionCount r (Equiv.swap i j) := by
  have hdesc : (a * Equiv.swap i j) j < (a * Equiv.swap i j) i := by
    simpa only [Equiv.Perm.mul_apply, Equiv.swap_apply_right, Equiv.swap_apply_left] using ha
  have hcount := permutationInversionCount_mul_simpleReflection hij.symm hdesc
  change _ = _ + permutationInversionCount r (simpleReflection i j)
  rw [permutationInversionCount_simpleReflection hij.symm]
  simpa only [simpleReflection, mul_assoc, Equiv.swap_mul_self, mul_one] using hcount.symm

private theorem adjacentOuterConvergence_nonempty {r : ℕ} (n : ℕ) (l : Fin r → ℝ)
    (a : Equiv.Perm (Fin r)) {i j : Fin r} (hij : j.val = i.val + 1) (ha : a i < a j) :
    (kpNormalizedFlatOuterConvergenceSet n l a (Equiv.swap i j) ∩
      conjugateStrip n l (Equiv.swap i j)).Nonempty := by
  let b := Equiv.swap i j
  let index (k : Fin r) : ℕ := if k = j then i.val else k.val
  let ν (k : Fin r) : ℂ := ((-2 * (index k : ℝ) - l k : ℝ) : ℂ)
  have hweight (k : Fin r) : l k + (ν k).re = -2 * (index k : ℝ) := by
    dsimp only [ν, Complex.ofReal_re]
    ring
  have hindex (k : Fin r) : index k ≤ k.val := by
    by_cases hk : k = j
    · subst k
      simpa [index] using Nat.le_of_lt (by omega : i.val < j.val)
    · simp [index, hk]
  have hlt {k m : Fin r} (hkm : k < m) (hne : (k, m) ≠ (i, j)) :
      index k < index m := by
    have hkv : k.val < m.val := hkm
    by_cases hm : m = j
    · subst m
      have hki : k.val ≠ i.val := fun h => hne (Prod.ext (Fin.ext h) rfl)
      simp only [index, ite_eq_left rfl, ite_eq_right hkm.ne]
      omega
    · simpa only [index, ite_eq_right hm] using (hindex k).trans_lt hkv
  have hequal : l i + (ν i).re = l j + (ν j).re := by
    rw [hweight, hweight]
    simp [index]
  have hgap {k m : Fin r} (hkm : k < m) (hne : (k, m) ≠ (i, j)) :
      1 < (l k + (ν k).re) - (l m + (ν m).re) := by
    have hgap' : (index k : ℝ) + 1 ≤ (index m : ℝ) := by
      exact_mod_cast Nat.succ_le_of_lt (hlt hkm hne)
    rw [hweight, hweight]
    linarith
  have hsource : ν ∈ sourceStrip n l := by
    intro k m hkm
    by_cases hp : (k, m) = (i, j)
    · rcases Prod.mk.inj hp with ⟨rfl, rfl⟩
      simp [hequal]
    · have hnonpos := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg (α := ℝ) n)
          (show (l m + (ν m).re) - (l k + (ν k).re) ≤ 0 by linarith [hgap hkm hp])
      exact hnonpos.trans_lt zero_lt_one
  have hswap : permutationInversions r b = {(i, j)} := permutationInversions_adjacentSwap hij.symm
  have ⟨hproduct, hdisjoint⟩ := permutationInversions_mul_of_length_additive a b
    (inversionCount_mul_adjacentSwap_of_lt a hij ha)
  refine ⟨ν, ⟨hsource, ?_⟩, ?_⟩
  · intro p hp
    have hmap : (b⁻¹ p.1, b⁻¹ p.2) ∈
        (permutationInversions r a).map (permutationOnPairs b.symm).toEmbedding :=
      Finset.mem_map.mpr ⟨p, hp, rfl⟩
    have hmem : (b⁻¹ p.1, b⁻¹ p.2) ∈ permutationInversions r (a * b) := by
      rw [hproduct]
      exact Finset.mem_union_right _ hmap
    refine hgap ((mem_permutationInversions_iff r (a * b) _).mp hmem).1 ?_
    intro heq
    exact Finset.disjoint_left.mp hdisjoint (by rw [hswap, heq]; exact Finset.mem_singleton_self _) hmap
  · show kpWeylParameter b ν ∈ sourceStrip n (fun k => l (b⁻¹ k))
    intro k m hkm
    rcases lt_or_gt_of_ne ((b⁻¹).injective.ne hkm.ne) with hp | hp
    · exact hsource _ _ hp
    · have hrev : (b⁻¹ m, b⁻¹ k) ∈ permutationInversions r b := by
        refine (mem_permutationInversions_iff r b _).mpr ⟨hp, ?_⟩
        simpa only [Equiv.Perm.coe_inv, Equiv.apply_symm_apply] using hkm
      rw [hswap, Finset.mem_singleton] at hrev
      obtain ⟨hmi, hkj⟩ := Prod.mk.inj hrev
      simp [kpWeylParameter, hmi, hkj, hequal]

attribute [local instance] trivialCoefficientAction

variable {K : Type*} [Field K] [NumberField K] {n : ℕ} [NeZero n] {r : ℕ}
  {A : Type*} [CommGroup A] [Finite A]
  {D : RestrictedProductCocycleData (adelicTameLinearLevel (kpNumberFieldIntegralRings (K := K))
    (kpNumberFieldTamePlaces (K := K) n) r) A} {c : ℤ}
  [∀ v, TopologicalSpace (D.localCocycle v).Extension]
  [∀ v, IsTopologicalGroup (D.localCocycle v).Extension]
  {hOpen : ∀ᶠ v in cofinite, IsOpen (D.liftedLevel v : Set (D.localCocycle v).Extension)}
  {hπ : ∀ v, IsLocalHomeomorph (projection (D.localCocycle v))}
  {hA : ∀ a : A, a ^ n = 1} {σ : RationalGL K r →* D.cocycle.Extension}
  {hσ : ∀ γ, kpNumberFieldAdelicProjection D (σ γ) = AdelicGL.rational K r γ}
  {ω : kpPowerCenterPreimage D c →* ℂˣ} {ε : A →* ℂˣ} {l : Fin r → ℝ}
  {μ : @Measure (Adeles K) (borel (Adeles K))}
  {N : Equiv.Perm (Fin r) → (D.cocycle.Extension → ℂ) → D.cocycle.Extension → ℂ}
  {χ : Fin r → Fin r → HeckeCharacter K} {Λ : Fin r → Fin r → ℂ → ℂ}

local notation "E" => D.cocycle.Extension
local notation "P" => kpNumberFieldAdelicProjection D
local notation "S" => kpEisensteinSections D c σ hOpen hπ hA hσ
local notation "W" => Equiv.Perm (Fin r)
local notation "V" => (Fin r → ℂ)
local notation "ωw" => kpEisensteinWeylCharacter D c σ hσ

/-- The normalized flat-value cocycle for a length-increasing right adjacent step. -/
def KPNormalizedFlatAdjacentIncreasingStatement : Prop :=
  have := ‹Finite A›;
  ∀ (a : W) {i j : Fin r}, j.val = i.val + 1 → a i < a j →
    ∀ {f : E → ℂ}, f ∈ S ω → ∀ {F : V → E → ℂ}, IsFlatBorelFamily P f F →
      (∀ ν ∈ sourceStrip n l,
        kpNormalizedFlatSection D N (Equiv.swap i j) F ν ∈ S (ωw (Equiv.swap i j) ω)) →
      ∀ ν ∈ sourceStrip n l ∩ conjugateStrip n l (Equiv.swap i j),
        N (a * Equiv.swap i j) (F ν) = N a (N (Equiv.swap i j) (F ν))

set_option maxHeartbeats 1500000 in
theorem IsKPNormalizedIntertwiningFamily.flatValue_mul_adjacent_of_lt
    (hN : IsKPNormalizedIntertwiningFamily D c hOpen hπ hA σ hσ ε μ N)
    (hμ : IsCovolumeOneAdeleHaar μ)
    (hω : IsKPEisensteinCharacter D c σ ε ω) (hl : IsKPEisensteinExponent D c ω l)
    (hχ : ∀ i j, i ≠ j → IsKPRootPowerHeckeCharacter D c ω i j (χ i j))
    (hχinv : ∀ i j, i ≠ j → χ j i = (χ i j)⁻¹)
    (hΛ : ∀ i j, i ≠ j → (χ i j).IsCompletedLFunction (Λ i j)) :
    KPNormalizedFlatAdjacentIncreasingStatement (D := D) (c := c) (hOpen := hOpen)
      (hπ := hπ) (hA := hA) (hσ := hσ) (ω := ω) (l := l) (N := N) := by
  intro a i j hij ha f hf F hF hsec ν hν
  let b := Equiv.swap i j
  let C := kpNormalizedFlatOuterConvergenceSet n l a b ∩ conjugateStrip n l b
  let R : Set V := {z | IsKPIntertwiningNormalizationRegular n Λ z}
  have hCo : IsOpen C := (isOpen_kpNormalizedFlatOuterConvergenceSet n l a b).inter
    ((isOpen_strip n _).preimage (kpWeylParameterHomeomorph b).continuous)
  have hRo : IsOpen R := isOpen_kpIntertwiningNormalizationRegular n Λ
  obtain ⟨z₀, hz₀C, hz₀R⟩ := (dense_kpIntertwiningNormalizationRegular n hΛ).inter_open_nonempty
    C hCo (adjacentOuterConvergence_nonempty n l a hij ha)
  have hconj := (isConjugateCharacter_iff_kpEisensteinWeylCharacter D c σ hσ b ω
    (ωw b ω)).mpr rfl
  have hlb := IsKPEisensteinExponent.weyl D c σ hσ hl b
  have hωb := IsKPEisensteinCharacter.weyl D c σ hσ hOpen hω b
  let χb (k m : Fin r) := χ (b⁻¹ k) (b⁻¹ m)
  let Λb (k m : Fin r) := Λ (b⁻¹ k) (b⁻¹ m)
  have hχb (k m : Fin r) (hkm : k ≠ m) :
      IsKPRootPowerHeckeCharacter D c (ωw b ω) k m (χb k m) :=
    isKPRootPowerHeckeCharacter_weyl_pullback hσ hχ b hkm
  have hχbinv (k m : Fin r) (hkm : k ≠ m) : χb m k = (χb k m)⁻¹ :=
    hχinv _ _ ((b⁻¹).injective.ne hkm)
  have hΛb (k m : Fin r) (hkm : k ≠ m) : (χb k m).IsCompletedLFunction (Λb k m) :=
    hΛ _ _ ((b⁻¹).injective.ne hkm)
  have hevent : (fun z => N (a * b) (F z)) =ᶠ[𝓝 z₀] (fun z => N a (N b (F z))) := by
    filter_upwards [(hCo.inter hRo).mem_nhds ⟨hz₀C, hz₀R⟩] with z hz
    have hzC : z ∈ C := hz.1
    have hzreg : IsKPIntertwiningNormalizationRegular n Λ z := hz.2
    have hzbreg : IsKPIntertwiningNormalizationRegular n Λb (kpWeylParameter b z) :=
      fun k m hkm => hzreg _ _ ((b⁻¹).injective.ne hkm)
    have hinner := flatBorelFamily_kpNormalizedFlatSection (N := N) b F z
    have houter := hN.eq_factor_mul_integral_of_inversions hμ hωb hlb hχb hχbinv hΛb a
      (hsec z hzC.1.1) (isFlatBorelFamily_flatBorelFamily P (kpNormalizedFlatSection D N b F z))
      (kpWeylParameter b z) ⟨hzC.2, hzC.1.2⟩ hzbreg
    funext g
    rw [hN.eq_factor_mul_outer_integral_of_length_additive hμ hω hl hχ hχinv hΛ a b
      (inversionCount_mul_adjacentSwap_of_lt a hij ha) hf hF hsec z hzC.1 hzreg g]
    simpa only [hinner] using (houter g).symm
  exact (hN.flatValueCocycleAt_of_eventuallyEq hμ hω hl hχ hχinv hΛ a b hconj hf hF hsec
    ⟨hz₀C.1.1, hz₀C.2⟩ hevent hν).2

end Langlands.KazhdanPatterson
