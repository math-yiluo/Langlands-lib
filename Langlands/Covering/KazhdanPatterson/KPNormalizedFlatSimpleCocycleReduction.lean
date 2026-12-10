import Langlands.Covering.KazhdanPatterson.KPNormalizedFlatSmoothness
import Langlands.Covering.KazhdanPatterson.KPNormalizedIntertwiningFamilyLaws
import Langlands.Covering.KazhdanPatterson.KPNormalizedIntertwiningRegularCocycle
import Langlands.Group.GL.InversionRoots
import Langlands.Group.GL.PositiveIntertwiningSpherical

/-! # Reduction of the flat cocycle to adjacent transpositions -/

open Filter MeasureTheory NumberField TopologicalSpace Topology
open scoped Classical Topology commutatorElement

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 256

namespace Langlands.KazhdanPatterson

open Langlands.Covering.GenuineAutomorphic Langlands.GeneralLinear Langlands.Global
open NormalizedTwoCocycle.Extension (projection)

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
  {ε : A →* ℂˣ} {μ : @Measure (Adeles K) (borel (Adeles K))}
  {N : Equiv.Perm (Fin r) → (D.cocycle.Extension → ℂ) → D.cocycle.Extension → ℂ}

local notation "E" => D.cocycle.Extension
local notation "P" => kpNumberFieldAdelicProjection D
local notation "S" => kpEisensteinSections D c σ hOpen hπ hA hσ
local notation "W" => Equiv.Perm (Fin r)
local notation "V" => (Fin r → ℂ)
local notation "Ω" => (kpPowerCenterPreimage D c →* ℂˣ)
local notation "conjugate" => kpEisensteinWeylCharacter D c σ hσ

private abbrev normalizedStrip (n : ℕ) {r : ℕ} (l : Fin r → ℝ) : Set (Fin r → ℂ) :=
  {ν | ∀ i j : Fin r, i < j → (n : ℝ) * ((l j + (ν j).re) - (l i + (ν i).re)) < 1}

omit [NeZero n] in
private theorem mem_conjugate_strip_of_inversions_subset {b w : W} {l : Fin r → ℝ}
    {ν : V} (hν : ν ∈ normalizedStrip n l)
    (hb : kpWeylParameter b ν ∈ normalizedStrip n (fun i => l (b⁻¹ i)))
    (hinv : permutationInversions r w ⊆ permutationInversions r b) :
    kpWeylParameter w ν ∈ normalizedStrip n (fun i => l (w⁻¹ i)) := by
  intro i j hij
  rcases lt_or_gt_of_ne ((w⁻¹).injective.ne hij.ne) with hp | hp
  · exact hν _ _ hp
  · have hreversed : (w⁻¹ j, w⁻¹ i) ∈ permutationInversions r w := by
      refine (mem_permutationInversions_iff r w _).mpr ⟨hp, ?_⟩
      simpa only [Equiv.Perm.coe_inv, Equiv.apply_symm_apply] using hij
    have hlt : b (w⁻¹ i) < b (w⁻¹ j) :=
      ((mem_permutationInversions_iff r b _).mp (hinv hreversed)).2
    simpa only [kpWeylParameter, Equiv.Perm.coe_inv, Equiv.symm_apply_apply]
      using hb _ _ hlt

/-- On the common strip for an adjacent transposition, normalized flat values
satisfy the increasing composition law and the square law. -/
def KPNormalizedFlatSimpleCocycleLaws
    (N : W → (E → ℂ) → E → ℂ) : Prop :=
  ∀ ⦃ω : Ω⦄ ⦃l : Fin r → ℝ⦄,
    IsKPEisensteinCharacter D c σ ε ω → IsKPEisensteinExponent D c ω l →
  ∀ ⦃i j : Fin r⦄, j.val = i.val + 1 →
  ∀ ⦃f : E → ℂ⦄, f ∈ S ω → ∀ ⦃F : V → E → ℂ⦄, IsFlatBorelFamily P f F →
  ∀ ⦃ν : V⦄, ν ∈ normalizedStrip n l →
    kpWeylParameter (Equiv.swap i j) ν ∈
      normalizedStrip n (fun k => l ((Equiv.swap i j)⁻¹ k)) →
    (∀ a : W, a i < a j →
      N (a * Equiv.swap i j) (F ν) = N a (N (Equiv.swap i j) (F ν))) ∧
    N (Equiv.swap i j) (N (Equiv.swap i j) (F ν)) = F ν

variable (hN : IsKPNormalizedIntertwiningFamily D c hOpen hπ hA σ hσ ε μ N)
  (hμ : IsCovolumeOneAdeleHaar μ)
  (hroot : ∀ (ω : kpPowerCenterPreimage D c →* ℂˣ), IsKPEisensteinCharacter D c σ ε ω →
    ∀ i j : Fin r, i ≠ j → ∃ χ : HeckeCharacter K, IsKPRootPowerHeckeCharacter D c ω i j χ)
  (hcomm : ∀ i j : Fin r, i ≠ j → ∀ (m m' : D.cocycle.Extension) (x y : Ideles K),
    kpNumberFieldAdelicProjection D m = kpCorootMatrix i j x →
    kpNumberFieldAdelicProjection D m' = kpCorootMatrix i j y →
      ⁅m, m'⁆ ^ (n * (n - 1) / 2) = 1)

include hN hμ hroot hcomm in
private theorem normalizedSection_mem {ω ω' : Ω} {l : Fin r → ℝ}
    (hω : IsKPEisensteinCharacter D c σ ε ω) (hl : IsKPEisensteinExponent D c ω l)
    (w : W) (hω' : IsConjugateCharacter (σ (GroupScheme.GeneralLinear.permGL K w)) ω ω')
    {f : E → ℂ} (hf : f ∈ S ω) {F : V → E → ℂ} (hF : IsFlatBorelFamily P f F)
    {ν : V} (hν : ν ∈ normalizedStrip n l) :
    kpNormalizedFlatSection D N w F ν ∈ S ω' := by
  obtain ⟨χ, Λ, hχ, hχinv, hΛ⟩ := exists_kpIntertwiningNormalizationFactors hA (hroot ω hω) hcomm
  exact hN.kpNormalizedFlatSection_mem_sections hμ hω hl hχ hχinv hΛ hroot hcomm w hω' hf hF hν

variable (hSimple : KPNormalizedFlatSimpleCocycleLaws (hOpen := hOpen) (hπ := hπ)
  (hA := hA) (hσ := hσ) (ε := ε) N)

include hN hμ hroot hcomm hSimple in
private theorem flatValue_rightSimple {ω : Ω} {l : Fin r → ℝ}
    (hω : IsKPEisensteinCharacter D c σ ε ω) (hl : IsKPEisensteinExponent D c ω l)
    (a : W) {i j : Fin r} (hij : j.val = i.val + 1)
    {f : E → ℂ} (hf : f ∈ S ω) {F : V → E → ℂ} (hF : IsFlatBorelFamily P f F)
    {ν : V} (hν : ν ∈ normalizedStrip n l)
    (hs : kpWeylParameter (Equiv.swap i j) ν ∈
      normalizedStrip n (fun k => l ((Equiv.swap i j)⁻¹ k))) :
    N (a * Equiv.swap i j) (F ν) = N a (N (Equiv.swap i j) (F ν)) := by
  have hij' : i < j := by rw [Fin.lt_def]; omega
  obtain ⟨hincrease, hsquare⟩ := hSimple hω hl hij hf hF hν hs
  rcases lt_or_gt_of_ne (a.injective.ne hij'.ne) with hlt | hgt
  · exact hincrease a hlt
  · let s := Equiv.swap i j
    let f' := kpNormalizedFlatSection D N s F ν
    have hconj := (isConjugateCharacter_iff_kpEisensteinWeylCharacter D c σ hσ s ω
      (conjugate s ω)).mpr rfl
    have hf' : f' ∈ S (conjugate s ω) :=
      normalizedSection_mem hN hμ hroot hcomm hω hl s hconj hf hF hν
    have hω' := IsKPEisensteinCharacter.weyl D c σ hσ hOpen hω s
    have hl' := IsKPEisensteinExponent.weyl D c σ hσ hl s
    have hss : s * s = 1 := Equiv.swap_mul_self i j
    have hback : kpWeylParameter s (kpWeylParameter s ν) ∈
        normalizedStrip n (fun k => l (s⁻¹ (s⁻¹ k))) := by
      have hlinv : (fun k => l (s⁻¹ (s⁻¹ k))) = l := by
        funext k
        change l ((s⁻¹ * s⁻¹) k) = l k
        rw [← mul_inv_rev, hss, inv_one, Equiv.Perm.one_apply]
      rw [hlinv, ← kpWeylParameter_mul, hss]
      exact hν
    have hlt' : (a * s) i < (a * s) j := by
      simpa only [s, Equiv.Perm.mul_apply, Equiv.swap_apply_left, Equiv.swap_apply_right] using hgt
    have hreverse := (hSimple hω' hl' hij hf' (isFlatBorelFamily_flatBorelFamily P f')
      hs hback).1 (a * s) hlt'
    rw [flatBorelFamily_kpNormalizedFlatSection s F ν, mul_assoc, hss, mul_one, hsquare] at hreverse
    exact hreverse.symm

set_option maxHeartbeats 800000 in
include hN hμ hroot hcomm hSimple in
private theorem flatValue_comp_of_simple {ω : Ω} {l : Fin r → ℝ}
    (hω : IsKPEisensteinCharacter D c σ ε ω) (hl : IsKPEisensteinExponent D c ω l)
    (a b : W)
    {f : E → ℂ} (hf : f ∈ S ω) {F : V → E → ℂ} (hF : IsFlatBorelFamily P f F)
    {ν : V} (hν : ν ∈ normalizedStrip n l)
    (hbν : kpWeylParameter b ν ∈ normalizedStrip n (fun k => l (b⁻¹ k))) :
    N (a * b) (F ν) = N a (N b (F ν)) := by
  induction hm : permutationInversionCount r b using Nat.strong_induction_on
      generalizing b ω l f F ν with
  | _ m ih =>
    by_cases hb : b = 1
    · subst b
      rw [mul_one, hN.one_flatValue hω hl (fun i j hij => hroot ω hω i j hij.ne) hf hF hν]
    obtain ⟨i, j, hij, hdesc⟩ := PositiveSpherical.exists_adjacent_descent hb
    let s := Equiv.swap i j
    let b' := b * s
    have hb' : b' * s = b := by simp only [b', s, mul_assoc, Equiv.swap_mul_self, mul_one]
    have hlength : permutationInversionCount r b' + 1 = permutationInversionCount r b :=
      permutationInversionCount_mul_simpleReflection hij.symm hdesc
    have hlenS : permutationInversionCount r s = 1 :=
      permutationInversionCount_simpleReflection hij.symm
    have hadd : permutationInversionCount r (b' * s) =
        permutationInversionCount r b' + permutationInversionCount r s := by
      rw [hb', hlenS, hlength]
    have hsub : permutationInversions r s ⊆ permutationInversions r b := by
      intro p hp
      rw [← hb', (permutationInversions_mul_of_length_additive b' s hadd).1]
      exact Finset.mem_union.mpr (Or.inl hp)
    have hs := mem_conjugate_strip_of_inversions_subset hν hbν hsub
    have hb's : kpWeylParameter b' (kpWeylParameter s ν) ∈
        normalizedStrip n (fun k => l (s⁻¹ (b'⁻¹ k))) := by
      have hex : (fun k => l ((b' * s)⁻¹ k)) = fun k => l (s⁻¹ (b'⁻¹ k)) := by
        simp only [mul_inv_rev, Equiv.Perm.mul_apply]
      rwa [← kpWeylParameter_mul, ← hex, hb']
    let f' := kpNormalizedFlatSection D N s F ν
    have hconj := (isConjugateCharacter_iff_kpEisensteinWeylCharacter D c σ hσ s ω
      (conjugate s ω)).mpr rfl
    have hf' : f' ∈ S (conjugate s ω) :=
      normalizedSection_mem hN hμ hroot hcomm hω hl s hconj hf hF hν
    have hω' := IsKPEisensteinCharacter.weyl D c σ hσ hOpen hω s
    have hl' := IsKPEisensteinExponent.weyl D c σ hσ hl s
    have hshort : permutationInversionCount r b' < m := by omega
    have hrec := ih _ hshort hω' hl' b' hf' (isFlatBorelFamily_flatBorelFamily P f') hs hb's rfl
    rw [flatBorelFamily_kpNormalizedFlatSection s F ν] at hrec
    have hright := flatValue_rightSimple hN hμ hroot hcomm hSimple hω hl b' hij hf hF hν hs
    calc
      N (a * b) (F ν) = N ((a * b') * s) (F ν) := by rw [mul_assoc, hb']
      _ = N (a * b') (N s (F ν)) :=
        flatValue_rightSimple hN hμ hroot hcomm hSimple hω hl (a * b') hij hf hF hν hs
      _ = N a (N b' (N s (F ν))) := hrec
      _ = N a (N b (F ν)) := by rw [← hright, hb']

include hN hμ hroot hcomm hSimple in
/-- The two adjacent-transposition laws imply the cocycle on every common strip. -/
theorem IsKPNormalizedIntertwiningFamily.flatValueCocycleAt_of_simple
    {ω ω' : Ω} {l : Fin r → ℝ}
    (hω : IsKPEisensteinCharacter D c σ ε ω) (hl : IsKPEisensteinExponent D c ω l)
    (a b : W) (hω' : IsConjugateCharacter (σ (GroupScheme.GeneralLinear.permGL K b)) ω ω')
    {f : E → ℂ} (hf : f ∈ S ω) {F : V → E → ℂ} (hF : IsFlatBorelFamily P f F)
    {ν : V} (hν : ν ∈ normalizedStrip n l)
    (hbν : kpWeylParameter b ν ∈ normalizedStrip n (fun k => l (b⁻¹ k))) :
    KPNormalizedFlatValueCocycleAt (hOpen := hOpen) (hπ := hπ) (hA := hA) (hσ := hσ)
      N a b ω' (F ν) ν :=
  ⟨⟨kpNormalizedFlatSection D N b F ν,
    normalizedSection_mem hN hμ hroot hcomm hω hl b hω' hf hF hν,
    flatBorelFamily_kpNormalizedFlatSection b F ν⟩,
    flatValue_comp_of_simple hN hμ hroot hcomm hSimple hω hl a b hf hF hν hbν⟩

end Langlands.KazhdanPatterson
