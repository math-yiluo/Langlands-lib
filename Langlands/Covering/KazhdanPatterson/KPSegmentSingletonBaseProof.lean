import Langlands.Covering.KazhdanPatterson.KPSegmentSingletonBaseStatement
import Langlands.Covering.KazhdanPatterson.KPSingletonSegmentPairs
import Langlands.Covering.KazhdanPatterson.KPSingletonMiddleProduct

/-!
# A one-member segment inside a segment of length two or three (proof)

This module proves `KPSegmentSingletonBaseStatement`: Lapid and Mínguez, Lemma A.6 (for `Z`), and
the case `[-1, 1] × [0]` of their Lemma A.7, for the Kazhdan–Patterson covers.
-/

noncomputable section

namespace Langlands.KazhdanPatterson

open _root_.CategoryTheory
open GeneralLinear (BlockShape)
open NormalizedTwoCocycle.Extension (inl projection projection_inl)

attribute [local instance] trivialCoefficientAction

universe u

section KPFamily

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {n : ℕ} [NeZero n]
  (hζ : (primitiveRoots n F).Nonempty) (H : Fˣ →* Fˣ →* rootsOfUnity n F)
  (hH : H = KTheory.hilbertNormResiduePairing hζ ∨ H = (KTheory.hilbertNormResiduePairing hζ)⁻¹)
  (hn : (n : F) ≠ 0) (hA : ∀ a : rootsOfUnity n F, a ^ n = 1) (c : ℤ)
  (hc : ∀ s, (typeASteinbergProjection s F).ker ≤ Subgroup.center (TypeASteinbergGroup s F))
  (ψ : ∀ s, (typeASteinbergProjection s F).ker →* rootsOfUnity n F)
  (hψ : ∀ s α x y, ψ s (typeASteinbergDefect α x y) = H⁻¹ x y)
  (D : ∀ s, LocalSplitData (projection
    ((steinbergKPCocycle (hc s) (ψ s) n hn hA H 0).pointwiseMul (determinantTwist H c))))
  (ε : FaithfulCoefficientCharacter (rootsOfUnity n F))

set_option quotPrecheck false

local notation "KK" => fun s => steinbergKPCocycle (hc s) (ψ s) n hn hA H 0
local notation "𝒢" => fun s : ℕ => CentralTwoCocycle.pointwiseMul
  (steinbergKPCocycle (hc s) (ψ s) n hn hA H 0) (determinantTwist H c)
local notation "LT" => kpLineTwist H hn hA c hc ψ ε D

set_option maxHeartbeats 16000000 in
include hζ hH hψ in
/-- **A segment of length three and a one-member segment at its middle member commute** (Lapid
and Mínguez, proof of Lemma A.7, the case `[-1, 1] × [0]`). Let `Δ₁ = [a, a + 2]_ρ` and let `Δ₂`
have one member, weakly equivalent to `ρ ν_ρ ^ (a + 1)`. Then `Z(Δ₁)` and `Z(Δ₂)` commute. -/
theorem kpSegmentsCommute_singleton_middle
    (Δ₁ Δ₂ : KPCuspidalSegment.{u, u} hn hA (KK) H c D ε) (h₁ : Δ₁.val.length = 3)
    (h₂ : Δ₂.val.length = 1) (hw : Δ₂.memberWeakClass 0 = Δ₁.memberWeakClass 1) :
    KPSegmentsCommute hn hA (KK) H c D ε Δ₁ Δ₂ := by
  obtain ⟨⟨r₁, hr₁, ρ₁, e₁, a₁, L₁, hL₁⟩, ⟨hirr₁, hq₁⟩, hexp₁⟩ := Δ₁
  obtain ⟨⟨r₂, hr₂, ρ₂, e₂, a₂, L₂, hL₂⟩, ⟨hirr₂, hq₂⟩, hexp₂⟩ := Δ₂
  change L₁ = 3 at h₁
  change L₂ = 1 at h₂
  subst h₁ h₂
  have hr : r₂ = r₁ := congrArg Sigma.fst hw
  subst hr
  have hcomm := kpIrreducibleProductCommutationFor hζ H hH hn hA c hc ψ hψ D ε
  intro ω₁ ω₂ Z₁ Z₂ hZ₁ hZ₂ N h h' ω P₁₂ P₂₁ hP₁₂ hP₂₁
  obtain rfl : N = (3 + 1) * r₂ := h.symm.trans (kpPair_rank_sum 3 1 r₂)
  let : TopologicalSpace ((𝒢) r₂).Extension := (D r₂).topology
  let : TopologicalSpace ((𝒢) ((3 + 1) * r₂)).Extension := (D ((3 + 1) * r₂)).topology
  have hm₁ := KPSegment.member_isIrreducible
    (⟨r₂, hr₁, ρ₁, e₁, a₁, 3, hL₁⟩ : KPSegment.{u, u, u} (𝒢) D ε) 1 hirr₁
  have hm₂ := KPSegment.member_isIrreducible
    (⟨r₂, hr₂, ρ₂, e₂, a₂, 1, hL₂⟩ : KPSegment.{u, u, u} (𝒢) D ε) 0 hirr₂
  have hweq := (kpWeakClassOf_eq_iff (hn := hn) (K := KK) (H := H) (c := c) (D := D) (ε := ε)
    (s := r₂) hm₂ hm₁).mp hw
  have hJ₁ := IsKPSegmentSocle.uniformJacquet_tensor hζ H hH hn hA c hc ψ hψ D ε
    ⟨⟨r₂, hr₁, ρ₁, e₁, a₁, 3, hL₁⟩, ⟨hirr₁, hq₁⟩, hexp₁⟩ hZ₁
    (kpHilbertFamilyBlockMapData hζ H hH hn hA c hc ψ hψ (Nat.mul_pos (by norm_num) hr₁)
      (BlockShape.uniform 3 r₂ hr₁))
  have hJ₂ := IsKPSegmentSocle.uniformJacquet_tensor hζ H hH hn hA c hc ψ hψ D ε
    ⟨⟨r₂, hr₂, ρ₂, e₂, a₂, 1, hL₂⟩, ⟨hirr₂, hq₂⟩, hexp₂⟩ hZ₂
    (kpHilbertFamilyBlockMapData hζ H hH hn hA c hc ψ hψ (Nat.mul_pos Nat.one_pos hr₂)
      (BlockShape.uniform 1 r₂ hr₂))
  have hJ₁' := IsGenuineMetaplecticTensorProduct.congr_family_kp H hn hA c hc ψ D ε
    (fam' := fun j : Fin (BlockShape.uniform 3 r₂ hr₁).length =>
      LT (![e₁ * (a₁ : ℝ), e₁ * (a₁ : ℝ) + e₁, e₁ * (a₁ : ℝ) + e₁ + e₁] j) ρ₁) (by
      funext j
      obtain ⟨_ | _ | _ | k, hk⟩ := j
      · show LT (e₁ * ((a₁ : ℝ) + ((0 : ℕ) : ℝ))) ρ₁ = LT (e₁ * (a₁ : ℝ)) ρ₁
        congr 1
        push_cast
        ring
      · show LT (e₁ * ((a₁ : ℝ) + ((1 : ℕ) : ℝ))) ρ₁ = LT (e₁ * (a₁ : ℝ) + e₁) ρ₁
        congr 1
        push_cast
        ring
      · show LT (e₁ * ((a₁ : ℝ) + ((2 : ℕ) : ℝ))) ρ₁ = LT (e₁ * (a₁ : ℝ) + e₁ + e₁) ρ₁
        congr 1
        push_cast
        ring
      · exact absurd hk (by change ¬ k + 1 + 1 + 1 < 3; omega)) hJ₁
  have hJ₂' : IsGenuineMetaplecticTensorProduct (BlockShape.uniform 1 r₂ hr₂) n ((𝒢) (1 * r₂)) hn
      (D (1 * r₂)) ε (fun i => (KK) ((BlockShape.uniform 1 r₂ hr₂).size i)) H c
      (kpHilbertFamilyBlockMapData hζ H hH hn hA c hc ψ hψ (Nat.mul_pos Nat.one_pos hr₂)
        (BlockShape.uniform 1 r₂ hr₂)) hA (fun i => D ((BlockShape.uniform 1 r₂ hr₂).size i))
      Nat.one_pos (fun _ => LT (e₁ * (a₁ : ℝ) + e₁) ρ₁) ω₂
      ((kpNormalizedJacquet ((𝒢) (1 * r₂)) (D (1 * r₂)) hn ε (BlockShape.uniform 1 r₂ hr₂)).obj
        Z₂) := by
    refine IsGenuineMetaplecticTensorProduct.of_block_weakEquivalences _ n _ hn
      (D (1 * r₂)) ε _ H c _ hA _ Nat.one_pos ?_ hJ₂
    intro i
    obtain ⟨_ | k, hk⟩ := i
    · have hm : LT (e₁ * ((a₁ : ℝ) + ((1 : ℕ) : ℝ))) ρ₁ = LT (e₁ * (a₁ : ℝ) + e₁) ρ₁ := by
        congr 1
        push_cast
        ring
      have h := hweq
      change IsKPWeaklyEquivalent _ _ _ _ _ _ _ _ (LT (e₁ * ((a₁ : ℝ) + ((1 : ℕ) : ℝ))) ρ₁) at h
      rw [hm] at h
      exact h
    · exact absurd hk (by change ¬ k + 1 < 1; omega)
  have hirr₁₂ := kpLine_middle_isIrreducible hζ H hH hn hA c hc ψ hψ D ε hr₂ ρ₁ hirr₁ hq₁ hexp₁
    (e₁ * (a₁ : ℝ)) Z₁ (IsKPSegmentSocle.isIrreducible hZ₁) _ ω₁ hJ₁' Z₂
    (IsKPSegmentSocle.isIrreducible hZ₂) _ ω₂ hJ₂' ω P₁₂ hP₁₂
  obtain ⟨e⟩ := hcomm.pair _ _ h h' (IsKPSegmentSocle.isIrreducible hZ₁)
    (IsKPSegmentSocle.isIrreducible hZ₂) hP₁₂ hP₂₁ hirr₁₂
  exact ⟨hirr₁₂, SmoothRep.isIrreducible_of_iso ((ObjectProperty.ι _).mapIso e) hirr₁₂, ⟨e⟩⟩

end KPFamily

/-- **Lapid and Mínguez, Lemma A.6 (for `Z`) and the case `[-1, 1] × [0]` of Lemma A.7, for the
Kazhdan–Patterson covers.** A one-member segment `Δ₂` weakly equivalent to a member of a segment
`Δ₁` of length two, or to the middle member of a segment of length three, commutes with `Δ₁`. -/
theorem kpSegmentSingletonBase : KPSegmentSingletonBaseStatement.{u} := by
  intro F _ _ _ _ n _ hζ hn hA H hH c hc ψ hψ D ε Δ₁ Δ₂ i h₂ hw hcase
  rcases hcase with h₁ | ⟨h₁, hi⟩
  · have hi2 : (i : ℕ) < 2 := by
      have := i.isLt
      change (i : ℕ) < Δ₁.val.length at this
      omega
    rcases (show (i : ℕ) = 0 ∨ (i : ℕ) = 1 by omega) with h0 | h0
    · exact kpSegmentsCommute_singleton_first hζ H hH hn hA c hc ψ hψ D ε Δ₁ Δ₂ h₁ h₂
        (hw.trans (by rw [h0]))
    · exact kpSegmentsCommute_singleton_last hζ H hH hn hA c hc ψ hψ D ε Δ₁ Δ₂ h₁ h₂
        (hw.trans (by rw [h0]))
  · exact kpSegmentsCommute_singleton_middle hζ H hH hn hA c hc ψ hψ D ε Δ₁ Δ₂ h₁ h₂
      (hw.trans (by rw [hi]))

end Langlands.KazhdanPatterson
