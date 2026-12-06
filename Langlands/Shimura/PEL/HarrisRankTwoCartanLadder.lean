import Langlands.Shimura.PEL.HarrisPacketDecomposition

/-! # The ladder of Cartan eigenvectors in a positive rank-two summand -/

noncomputable section

open Algebra NumberField Module
open scoped Classical TensorProduct InnerProductSpace

set_option autoImplicit false
set_option quotPrecheck false

namespace Langlands.Shimura.HarrisRankTwo

section Ladder

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  {H E F : Module.End ℂ V} {S : Submodule ℂ V}

private theorem pow_weight (K : Module.End ℂ V) (d : ℝ)
    (hd : H * K - K * H = (d : ℂ) • K) {r : ℝ} {x : V}
    (hx : H x = (r : ℂ) • x) (k : ℕ) :
    H ((K ^ k) x) = ((r + d * k : ℝ) : ℂ) • (K ^ k) x := by
  induction k with
  | zero => simpa only [pow_zero, Module.End.one_apply, Nat.cast_zero, mul_zero, add_zero] using hx
  | succ k ih =>
    rw [pow_succ', Module.End.mul_apply, weight_shift hd ih]
    congr 2
    push_cast
    ring

private theorem pow_mem (K : Module.End ℂ V) (hK : ∀ y ∈ S, K y ∈ S)
    {x : V} (hx : x ∈ S) (k : ℕ) : (K ^ k) x ∈ S := by
  induction k with
  | zero => simpa
  | succ k ih => rw [pow_succ', Module.End.mul_apply]; exact hK _ ih

private theorem exists_lowest_of_positive
    (hH : H.IsSymmetric) (hF : ∀ x ∈ S, F x ∈ S)
    (hpos : S ≤ weightSpan H (0 < ·))
    (hshift : H * F - F * H = ((-2 : ℝ) : ℂ) • F)
    {r : ℝ} {x : V} (hx : x ∈ S) (hx₀ : x ≠ 0) (hxH : H x = (r : ℂ) • x) :
    ∃ (s : ℝ) (v : V), 0 < s ∧ v ∈ S ∧ v ≠ 0 ∧ H v = (s : ℂ) • v ∧ F v = 0 := by
  have hw (k : ℕ) : H ((F ^ k) x) = ((r - 2 * k : ℝ) : ℂ) • (F ^ k) x := by
    simpa only [neg_mul, ← sub_eq_add_neg] using pow_weight F (-2) hshift hxH k
  have hz (k : ℕ) (hk : r - 2 * k ≤ 0) : (F ^ k) x = 0 := by
    have hd := disjoint_weightSpan hH (p := (0 < ·)) (q := (· ≤ 0))
      (fun r hr => not_le.mpr hr)
    exact (Submodule.mem_bot ℂ).mp
      (hd.le_bot ⟨hpos (pow_mem F hF hx k), mem_weightSpan hk (hw k)⟩)
  have hex : ∃ k : ℕ, (F ^ (k + 1)) x = 0 := by
    obtain ⟨k, hk⟩ := exists_nat_gt r
    refine ⟨k, hz (k + 1) ?_⟩
    push_cast
    linarith
  let k := Nat.find hex
  let v := (F ^ k) x
  have hv : v ≠ 0 := by
    intro hv₀
    by_cases hk : k = 0
    · exact hx₀ (by simpa only [v, hk, pow_zero, Module.End.one_apply] using hv₀)
    · let j := k - 1
      have hj : j + 1 = k := Nat.sub_add_cancel (Nat.pos_of_ne_zero hk)
      have hjk : j < k := by omega
      have hzj : (F ^ (j + 1)) x = 0 := by rw [hj]; exact hv₀
      exact Nat.find_min hex hjk hzj
  have hvF : F v = 0 := by
    simpa only [v, k, pow_succ', Module.End.mul_apply] using Nat.find_spec hex
  refine ⟨r - 2 * k, v, ?_, pow_mem F hF hx k, hv, hw k, hvF⟩
  exact lt_of_not_ge (fun hk => hv (hz k hk))

private theorem lowering_raising_pow
    (hcomm : E * F - F * E = H) (hshift : H * E - E * H = ((2 : ℝ) : ℂ) • E)
    {r : ℝ} {x : V} (hxH : H x = (r : ℂ) • x) (hxF : F x = 0) (k : ℕ) :
    F ((E ^ (k + 1)) x) = -(((k + 1 : ℝ) * (r + k)) : ℂ) • (E ^ k) x := by
  have h (y : V) : F (E y) = E (F y) - H y := by
    have hy := LinearMap.congr_fun hcomm y
    simp only [LinearMap.sub_apply, Module.End.mul_apply] at hy
    rw [← hy]
    abel
  induction k with
  | zero => simp [h, hxH, hxF, neg_smul]
  | succ k ih =>
    rw [pow_succ' E (k + 1), Module.End.mul_apply, h, ih, pow_weight E 2 hshift hxH,
      map_smul, ← Module.End.mul_apply, ← pow_succ' E k, ← sub_smul]
    congr 1
    push_cast
    ring

end Ladder

end Langlands.Shimura.HarrisRankTwo

namespace Langlands.Shimura.KottwitzReal

open HarrisRankTwo
open Langlands.Automorphic

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v w h

variable {E : Type u} {F : Type v} {A : Type w}
  [Field E] [NumberField E] [NumberField.IsTotallyReal E]
  [Field F] [NumberField F] [NumberField.IsTotallyComplex F]
  [Algebra E F] [IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A]
  {D : CentralSimpleUnitaryData E F A 2}
  {Φ : (E →+* ℝ) → (F →+* ℂ)} {C : HarrisSignatureCharts D.toSecondKindInvolution 2 Φ}
  (P : RealRepresentation.{u,v,w,h} D C)
  (S : Submodule ℂ P.finitePart.toSubmodule)

local notation "I" => (E →+* ℝ)
local notation "V" => P.finitePart.toSubmodule
local notation "Hπ" => P.lie (cartan D C)
local notation "Eπ" => P.lie (raising D C)
local notation "Fπ" => P.lie (lowering D C)

/-- In a nonzero stable rank-two summand of positive Cartan weights, there
is a lowest vector and an infinite ladder of nonzero raising iterates. -/
def HarrisRankTwoCartanLadderStatement : Prop :=
  (∀ τ : I, τ = C.distinguished) → P.IsUnitaryOnNormOne →
  PlaceComponent.IsStable P.compactAction P.lie S → S ≠ ⊥ → S ≤ weightSpan Hπ (0 < ·) →
  ∃ (r : ℝ) (x : V), 0 < r ∧ x ∈ S ∧ x ≠ 0 ∧ Hπ x = (r : ℂ) • x ∧ Fπ x = 0 ∧
    ∀ k : ℕ, (Eπ ^ k) x ∈ S ∧ (Eπ ^ k) x ≠ 0 ∧
      Hπ ((Eπ ^ k) x) = ((r + 2 * k : ℝ) : ℂ) • (Eπ ^ k) x ∧
      Fπ ((Eπ ^ (k + 1)) x) = -(((k + 1 : ℝ) * (r + k)) : ℂ) • (Eπ ^ k) x

set_option maxHeartbeats 800000 in
theorem harrisRankTwoCartanLadder : HarrisRankTwoCartanLadderStatement P S := by
  intro hone hu hS hS₀ hpos
  have hH := cartan_symmetric P hone hu
  have hcomm : Eπ * Fπ - Fπ * Eπ = Hπ := by
    simpa only [(triple D C).lie_e_f, LieRing.of_associative_ring_bracket] using
      (P.lie.map_lie (raising D C) (lowering D C)).symm
  have hE : Hπ * Eπ - Eπ * Hπ = ((2 : ℝ) : ℂ) • Eπ := by
    simpa only [(triple D C).lie_h_e_smul ℂ, map_smul, Complex.ofReal_ofNat,
      LieRing.of_associative_ring_bracket] using
      (P.lie.map_lie (cartan D C) (raising D C)).symm
  have hF : Hπ * Fπ - Fπ * Hπ = ((-2 : ℝ) : ℂ) • Fπ := by
    have h := (P.lie.map_lie (cartan D C) (lowering D C)).symm
    rw [(triple D C).lie_lie_smul_f ℂ, map_neg, map_smul, LieRing.of_associative_ring_bracket] at h
    rw [h]
    ext y
    simp
  obtain ⟨r, x, hx, hx₀, hxH⟩ := exists_weight_in_stable P hone hH S hS hS₀
  obtain ⟨s, v, hs, hv, hv₀, hvH, hvF⟩ :=
    exists_lowest_of_positive hH (hS.2 (lowering D C)) hpos hF hx hx₀ hxH
  have hl := lowering_raising_pow hcomm hE hvH hvF
  have hnonzero (k : ℕ) : (Eπ ^ k) v ≠ 0 := by
    induction k with
    | zero => simpa using hv₀
    | succ k ih =>
      intro hz
      have hc : -(((k + 1 : ℝ) * (s + k)) : ℂ) ≠ 0 := by
        apply neg_ne_zero.mpr
        exact_mod_cast (show (k + 1 : ℝ) * (s + k) ≠ 0 by positivity)
      apply smul_ne_zero hc ih
      rw [← hl k, hz, map_zero]
  exact ⟨s, v, hs, hv, hv₀, hvH, hvF, fun k =>
    ⟨pow_mem Eπ (hS.2 (raising D C)) hv k, hnonzero k, pow_weight Eπ 2 hE hvH k, hl k⟩⟩

end Langlands.Shimura.KottwitzReal
