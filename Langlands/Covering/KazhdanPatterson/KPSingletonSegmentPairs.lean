import Langlands.Covering.KazhdanPatterson.KPSingletonFirstLine
import Langlands.Covering.KazhdanPatterson.KPSegmentCommutationDuality
import Langlands.Covering.KazhdanPatterson.KPSegmentWeakClassDuality
import Langlands.Covering.KazhdanPatterson.KPSegmentSocleFullWord
import Langlands.Covering.KazhdanPatterson.KPSegmentSplitProducts

/-! # A segment of length two commutes with a one-member segment at either end -/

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

include hζ hH hψ in
/-- The uniform Jacquet module of a segment representation `Z(Δ)_ω` is a metaplectic tensor
product of the members of `Δ`, for every comparison (Kaplan, Lapid and Zou, Proposition 7.2). -/
theorem IsKPSegmentSocle.uniformJacquet_tensor
    (Δ : KPCuspidalSegment.{u, u} hn hA (KK) H c D ε)
    {ω : Subgroup.center ((𝒢) Δ.val.degree).Extension →* ℂˣ}
    {Z : KPFamilyRep (KK) H c ε D Δ.val.degree}
    (hZ : IsKPSegmentSocle hn hA (KK) H c D ε Δ.val ω Z)
    (m : KPShapeComparison (K := KK) (H := H) (c := c) Δ.val.shape) :
    IsGenuineMetaplecticTensorProduct Δ.val.shape n ((𝒢) Δ.val.degree) hn (D Δ.val.degree) ε
      (fun i => (KK) (Δ.val.shape.size i)) H c m hA (fun i => D (Δ.val.shape.size i))
      Δ.val.length_pos Δ.val.factors ω
      ((kpNormalizedJacquet ((𝒢) Δ.val.degree) (D Δ.val.degree) hn ε Δ.val.shape).obj Z) :=
  Δ.val.socle_fullWord hn hA (KK) H c D ε (kpHilbertPairing_skew hζ H hH)
    (kpHilbertPairing_radical hζ H hH) (kpHilbertFamily_diag hζ H hH hn hA c hc ψ hψ)
    (fun _ hs C => kpHilbertFamilyBlockMapData hζ H hH hn hA c hc ψ hψ hs C) Δ.property.1.1
    Δ.property.1.2 Δ.val.exponent Δ.property.2 (Or.inl rfl) ω Z hZ m

set_option maxHeartbeats 16000000 in
include hζ hH hψ in
/-- **A segment of length two and a one-member segment at its first member commute** (Lapid and
Mínguez, Lemma A.6, for `Z`). Let `Δ₁ = [a, a + 1]_ρ` and let `Δ₂` have one member, weakly
equivalent to `ρ ν_ρ ^ a`. Then `Z(Δ₁)` and `Z(Δ₂)` commute. -/
theorem kpSegmentsCommute_singleton_first
    (Δ₁ Δ₂ : KPCuspidalSegment.{u, u} hn hA (KK) H c D ε) (h₁ : Δ₁.val.length = 2)
    (h₂ : Δ₂.val.length = 1) (hw : Δ₂.memberWeakClass 0 = Δ₁.memberWeakClass 0) :
    KPSegmentsCommute hn hA (KK) H c D ε Δ₁ Δ₂ := by
  obtain ⟨⟨r₁, hr₁, ρ₁, e₁, a₁, L₁, hL₁⟩, ⟨hirr₁, hq₁⟩, hexp₁⟩ := Δ₁
  obtain ⟨⟨r₂, hr₂, ρ₂, e₂, a₂, L₂, hL₂⟩, ⟨hirr₂, hq₂⟩, hexp₂⟩ := Δ₂
  change L₁ = 2 at h₁
  change L₂ = 1 at h₂
  subst h₁ h₂
  have hr : r₂ = r₁ := congrArg Sigma.fst hw
  subst hr
  have hcomm := kpIrreducibleProductCommutationFor hζ H hH hn hA c hc ψ hψ D ε
  intro ω₁ ω₂ Z₁ Z₂ hZ₁ hZ₂ N h h' ω P₁₂ P₂₁ hP₁₂ hP₂₁
  obtain rfl : N = (2 + 1) * r₂ := h.symm.trans (kpPair_rank_sum 2 1 r₂)
  let : TopologicalSpace ((𝒢) r₂).Extension := (D r₂).topology
  let : TopologicalSpace ((𝒢) ((2 + 1) * r₂)).Extension := (D ((2 + 1) * r₂)).topology
  have hm₁ := KPSegment.member_isIrreducible
    (⟨r₂, hr₁, ρ₁, e₁, a₁, 2, hL₁⟩ : KPSegment.{u, u, u} (𝒢) D ε) 0 hirr₁
  have hm₂ := KPSegment.member_isIrreducible
    (⟨r₂, hr₂, ρ₂, e₂, a₂, 1, hL₂⟩ : KPSegment.{u, u, u} (𝒢) D ε) 0 hirr₂
  have hweq := (kpWeakClassOf_eq_iff (hn := hn) (K := KK) (H := H) (c := c) (D := D) (ε := ε)
    (s := r₂) hm₂ hm₁).mp hw
  have hJ₁ := IsKPSegmentSocle.uniformJacquet_tensor hζ H hH hn hA c hc ψ hψ D ε
    ⟨⟨r₂, hr₁, ρ₁, e₁, a₁, 2, hL₁⟩, ⟨hirr₁, hq₁⟩, hexp₁⟩ hZ₁
    (kpHilbertFamilyBlockMapData hζ H hH hn hA c hc ψ hψ (Nat.mul_pos Nat.two_pos hr₁)
      (BlockShape.uniform 2 r₂ hr₁))
  have hJ₂ := IsKPSegmentSocle.uniformJacquet_tensor hζ H hH hn hA c hc ψ hψ D ε
    ⟨⟨r₂, hr₂, ρ₂, e₂, a₂, 1, hL₂⟩, ⟨hirr₂, hq₂⟩, hexp₂⟩ hZ₂
    (kpHilbertFamilyBlockMapData hζ H hH hn hA c hc ψ hψ (Nat.mul_pos Nat.one_pos hr₂)
      (BlockShape.uniform 1 r₂ hr₂))
  have hJ₁' := IsGenuineMetaplecticTensorProduct.congr_family_kp H hn hA c hc ψ D ε
    (fam' := fun j : Fin (BlockShape.uniform 2 r₂ hr₁).length =>
      LT (![e₁ * (a₁ : ℝ), e₁ * (a₁ : ℝ) + e₁] j) ρ₁) (by
      funext j
      obtain ⟨_ | _ | k, hk⟩ := j
      · show LT (e₁ * ((a₁ : ℝ) + ((0 : ℕ) : ℝ))) ρ₁ = LT (e₁ * (a₁ : ℝ)) ρ₁
        congr 1
        push_cast
        ring
      · show LT (e₁ * ((a₁ : ℝ) + ((1 : ℕ) : ℝ))) ρ₁ = LT (e₁ * (a₁ : ℝ) + e₁) ρ₁
        congr 1
        push_cast
        ring
      · exact absurd hk (by change ¬ k + 1 + 1 < 2; omega)) hJ₁
  have hJ₂' : IsGenuineMetaplecticTensorProduct (BlockShape.uniform 1 r₂ hr₂) n ((𝒢) (1 * r₂)) hn
      (D (1 * r₂)) ε (fun i => (KK) ((BlockShape.uniform 1 r₂ hr₂).size i)) H c
      (kpHilbertFamilyBlockMapData hζ H hH hn hA c hc ψ hψ (Nat.mul_pos Nat.one_pos hr₂)
        (BlockShape.uniform 1 r₂ hr₂)) hA (fun i => D ((BlockShape.uniform 1 r₂ hr₂).size i))
      Nat.one_pos (fun _ => LT (e₁ * (a₁ : ℝ)) ρ₁) ω₂
      ((kpNormalizedJacquet ((𝒢) (1 * r₂)) (D (1 * r₂)) hn ε (BlockShape.uniform 1 r₂ hr₂)).obj
        Z₂) := by
    refine IsGenuineMetaplecticTensorProduct.of_block_weakEquivalences _ n _ hn
      (D (1 * r₂)) ε _ H c _ hA _ Nat.one_pos ?_ hJ₂
    intro i
    obtain ⟨_ | k, hk⟩ := i
    · have hm : LT (e₁ * ((a₁ : ℝ) + ((0 : ℕ) : ℝ))) ρ₁ = LT (e₁ * (a₁ : ℝ)) ρ₁ := by
        congr 1
        push_cast
        ring
      have h := hweq
      change IsKPWeaklyEquivalent _ _ _ _ _ _ _ _ (LT (e₁ * ((a₁ : ℝ) + ((0 : ℕ) : ℝ))) ρ₁) at h
      rw [hm] at h
      exact h
    · exact absurd hk (by change ¬ k + 1 < 1; omega)
  have hirr₁₂ := kpLine_first_isIrreducible hζ H hH hn hA c hc ψ hψ D ε hr₂ ρ₁ hirr₁ hq₁ hexp₁
    (e₁ * (a₁ : ℝ)) Z₁ (IsKPSegmentSocle.isIrreducible hZ₁) _ ω₁ hJ₁' Z₂
    (IsKPSegmentSocle.isIrreducible hZ₂) _ ω₂ hJ₂' ω P₁₂ hP₁₂
  obtain ⟨e⟩ := hcomm.pair _ _ h h' (IsKPSegmentSocle.isIrreducible hZ₁)
    (IsKPSegmentSocle.isIrreducible hZ₂) hP₁₂ hP₂₁ hirr₁₂
  exact ⟨hirr₁₂, SmoothRep.isIrreducible_of_iso ((ObjectProperty.ι _).mapIso e) hirr₁₂, ⟨e⟩⟩

set_option maxHeartbeats 4000000 in
include hζ hH hψ in
/-- **A segment of length two and a one-member segment at its last member commute** (Lapid and
Mínguez, Lemma A.6, for `Z`). Let `Δ₁ = [a, a + 1]_ρ` and let `Δ₂` have one member, weakly
equivalent to `ρ ν_ρ ^ (a + 1)`. Then `Z(Δ₁)` and `Z(Δ₂)` commute: the dual segments are in the
configuration of `kpSegmentsCommute_singleton_first`. -/
theorem kpSegmentsCommute_singleton_last
    (Δ₁ Δ₂ : KPCuspidalSegment.{u, u} hn hA (KK) H c D ε) (h₁ : Δ₁.val.length = 2)
    (h₂ : Δ₂.val.length = 1) (hw : Δ₂.memberWeakClass 0 = Δ₁.memberWeakClass 1) :
    KPSegmentsCommute hn hA (KK) H c D ε Δ₁ Δ₂ := by
  refine kpSegmentsCommute_of_contragredient hζ H hH hn hA c hc ψ hψ D ε
    (kpSegmentsCommute_singleton_first hζ H hH hn hA c hc ψ hψ D ε.inverse Δ₁.contragredient
      Δ₂.contragredient h₁ h₂ ?_)
  rw [KPCuspidalSegment.memberWeakClass_eq_weakClassAt,
    KPCuspidalSegment.memberWeakClass_eq_weakClassAt] at hw ⊢
  have h := KPCuspidalSegment.weakClassAt_contragredient_eq hw
  have hs₂ : Δ₂.contragredient.val.start = 1 - Δ₂.val.start - (Δ₂.val.length : ℤ) := rfl
  have hs₁ : Δ₁.contragredient.val.start = 1 - Δ₁.val.start - (Δ₁.val.length : ℤ) := rfl
  rw [hs₂, hs₁, h₁, h₂]
  convert h using 2 <;> push_cast <;> ring

end KPFamily

end Langlands.KazhdanPatterson
