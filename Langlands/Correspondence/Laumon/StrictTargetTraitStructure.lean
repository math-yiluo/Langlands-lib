import Langlands.Correspondence.Laumon.StrictTargetTrait
import Langlands.Correspondence.Laumon.EndRingSimplePoints
import Langlands.Correspondence.Laumon.CompletionConstants
import WeilConjectures.RingTheory.ProEtale.IntegralLocal
import WeilConjectures.RingTheory.ProEtale.WStrictlyLocalUniversalHomeomorphism

/-!
# The structure of the strict end ring

The strict end ring `endStrictRing k`, the integral closure of the end ring `endRing k` in the
maximal unramified subextension `endUnramifiedField k`, is a henselian discrete valuation ring
with uniformizer `t`. It is generated over the end ring by the geometric constants
`endConstants k`, its fraction field is `endUnramifiedField k`, and reduction modulo `t` maps
the constants isomorphically onto its residue ring. For a finite field `k` it is strictly
henselian.
-/

noncomputable section

universe u

open IsLocalRing

namespace Langlands.Henniart.Laumon

variable (k : Type u) [Field k]

set_option quotPrecheck false

local notation "Kn" => endUnramifiedField k
local notation "ι" => (endUnramifiedInclusion k).comp (endRing k).subtype
local notation "T" => (strictUniformizer k : endUnramifiedField k)
local notation "𝒮" => Subring.closure
  (Set.range ((endUnramifiedInclusion k).comp (endRing k).subtype) ∪
    {x : endUnramifiedField k | (x : endGenericClosure k) ∈ endConstants k})

section Integral

/-- The end ring as an algebra over which the strict end ring is integral. -/
@[reducible] def endStrictRingAlgebra : Algebra (endRing k) (endStrictRing k) :=
  (endStrictRingHom k).toAlgebra

/-- The strict end ring is integral over the end ring. -/
theorem isIntegral_endStrictRing :
    letI := endStrictRingAlgebra k
    Algebra.IsIntegral (endRing k) (endStrictRing k) := by
  let := endStrictRingAlgebra k
  let := endStrictAlgebra k
  refine ⟨fun x => ?_⟩
  have hx : IsIntegral (endRing k) (x : Kn) := x.2
  let f : endStrictRing k →ₐ[endRing k] Kn :=
    { (endStrictRing k).subtype with commutes' := fun _ => rfl }
  exact (isIntegral_algHom_iff f Subtype.val_injective).mp hx

/-- The strict end ring is local: it is a domain integral over the henselian end ring. -/
instance isLocalRing_endStrictRing : IsLocalRing (endStrictRing k) :=
  letI := endStrictRingAlgebra k
  haveI := isIntegral_endStrictRing k
  IsLocalRing.of_henselianLocalRing_of_isIntegral_of_isDomain (R := endRing k)

/-- The strict end ring is henselian: it is local and integral over the henselian end ring. -/
instance henselianLocalRing_endStrictRing : HenselianLocalRing (endStrictRing k) :=
  letI := endStrictRingAlgebra k
  haveI := isIntegral_endStrictRing k
  HenselianLocalRing.of_isIntegral (endRing k) (endStrictRing k)

/-- The uniformizer `t` lies in the maximal ideal of the strict end ring. -/
theorem strictUniformizer_mem_maximalIdeal :
    strictUniformizer k ∈ maximalIdeal (endStrictRing k) := by
  let := endStrictRingAlgebra k
  have := isIntegral_endStrictRing k
  have h : ((maximalIdeal (endStrictRing k)).comap
      (algebraMap (endRing k) (endStrictRing k))).IsMaximal :=
    Ideal.isMaximal_under_of_isIntegral_of_isMaximal (R := endRing k) (S := endStrictRing k)
      (maximalIdeal (endStrictRing k))
  have ht : endUniformizer k .zero ∈ maximalIdeal (endRing k) :=
    (irreducible_endUniformizer k .zero).not_isUnit
  rw [← IsLocalRing.eq_maximalIdeal h] at ht
  exact ht

/-- The image of `t` in the maximal unramified subextension is nonzero. -/
theorem strictUniformizer_coe_ne_zero : T ≠ 0 := by
  intro h
  apply endUniformizer_ne_zero k FourierEnd.zero
  apply Subtype.ext
  apply (endUnramifiedInclusion k).injective
  rw [ZeroMemClass.coe_zero, map_zero]
  exact h

/-- The uniformizer `t` of the strict end ring is nonzero. -/
theorem strictUniformizer_ne_zero : strictUniformizer k ≠ 0 := fun h =>
  strictUniformizer_coe_ne_zero k (by rw [h]; rfl)

end Integral

section Closure

/-- The constants, as a subfield of the maximal unramified subextension. -/
def unramifiedConstants : Subfield Kn where
  carrier := {x | (x : endGenericClosure k) ∈ endConstants k}
  mul_mem' {a b} ha hb := by
    change ((a * b : Kn) : endGenericClosure k) ∈ endConstants k
    rw [IntermediateField.coe_mul]
    exact mul_mem ha hb
  one_mem' := by
    change ((1 : Kn) : endGenericClosure k) ∈ endConstants k
    rw [IntermediateField.coe_one]
    exact one_mem _
  add_mem' {a b} ha hb := by
    change ((a + b : Kn) : endGenericClosure k) ∈ endConstants k
    rw [IntermediateField.coe_add]
    exact add_mem ha hb
  zero_mem' := by
    change ((0 : Kn) : endGenericClosure k) ∈ endConstants k
    rw [IntermediateField.coe_zero]
    exact zero_mem _
  neg_mem' {a} ha := by
    change ((-a : Kn) : endGenericClosure k) ∈ endConstants k
    rw [IntermediateField.coe_neg]
    exact neg_mem ha
  inv_mem' a ha := by
    change ((a⁻¹ : Kn) : endGenericClosure k) ∈ endConstants k
    rw [IntermediateField.coe_inv]
    exact inv_mem ha

/-- Membership in `unramifiedConstants` is membership of the underlying element in the
constants. -/
theorem mem_unramifiedConstants_iff {x : Kn} :
    x ∈ unramifiedConstants k ↔ (x : endGenericClosure k) ∈ endConstants k :=
  Iff.rfl

/-- The uniformizer of the strict end ring is the image of the uniformizer of the end ring. -/
theorem strictUniformizer_coe_eq : T = ι (endUniformizer k .zero) :=
  rfl

/-- The image of an element of `k` is a constant. -/
theorem endConstantHom_mem_unramifiedConstants (a : k) :
    ι (endConstantHom k a) ∈ unramifiedConstants k :=
  (endConstantsHom k a).2

/-- A constant included in the strict end ring has the same underlying element. -/
theorem coe_strictConstantsHom_mk {c : Kn} (hc : c ∈ unramifiedConstants k) :
    ((strictConstantsHom k ⟨c, hc⟩ : endStrictRing k) : Kn) = c :=
  rfl

/-- The constants lie in the subring generated by the end ring and the constants. -/
theorem mem_closure_of_mem_unramifiedConstants {x : Kn} (hx : x ∈ unramifiedConstants k) :
    x ∈ 𝒮 :=
  Subring.subset_closure (Or.inr hx)

/-- The end ring lies in the subring generated by the end ring and the constants. -/
theorem mem_closure_of_endRing (r : endRing k) : ι r ∈ 𝒮 :=
  Subring.subset_closure (Or.inl ⟨r, rfl⟩)

/-- The uniformizer `t` lies in the subring generated by the end ring and the constants. -/
theorem strictUniformizer_mem_closure : T ∈ 𝒮 :=
  mem_closure_of_endRing k _

/-- The generators lie in the strict end ring. -/
theorem closure_le_endStrictRing : 𝒮 ≤ endStrictRing k := by
  refine Subring.closure_le.mpr ?_
  rintro x (⟨r, rfl⟩ | hx)
  · exact (endStrictRingHom k r).2
  · exact (strictConstantsHom k ⟨x, hx⟩).2

/-- The constants lie in the strict end ring. -/
theorem mem_endStrictRing_of_mem_unramifiedConstants {x : Kn}
    (hx : x ∈ unramifiedConstants k) : x ∈ endStrictRing k :=
  closure_le_endStrictRing k (mem_closure_of_mem_unramifiedConstants k hx)

/-- A nonzero constant is a unit of the strict end ring. -/
theorem isUnit_of_mem_unramifiedConstants {x : endStrictRing k}
    (hx : (x : Kn) ∈ unramifiedConstants k) (hx0 : x ≠ 0) : IsUnit x := by
  have hmem : (x : Kn)⁻¹ ∈ endStrictRing k :=
    mem_endStrictRing_of_mem_unramifiedConstants k (inv_mem hx)
  have hne : (x : Kn) ≠ 0 := fun h => hx0 (Subtype.ext h)
  exact IsUnit.of_mul_eq_one (⟨_, hmem⟩ : endStrictRing k) (Subtype.ext (mul_inv_cancel₀ hne))

/-- An element of the end ring is its constant term plus `t` times an element of the end ring. -/
theorem exists_endRing_eq_add_mul (r : endRing k) :
    ∃ q : endRing k, ι r = ι (endConstantHom k (endResidue k r)) + T * ι q := by
  obtain ⟨q, hq⟩ : endUniformizer k .zero ∣ r - endConstantHom k (endResidue k r) := by
    rw [endRing_dvd_iff, endPowerSeriesHom_endUniformizer, PowerSeries.X_dvd_iff,
      RingHom.map_sub, RingHom.map_sub, endPowerSeriesHom_endConstantHom,
      PowerSeries.constantCoeff_C, ← endResidue_apply, sub_self]
  refine ⟨q, ?_⟩
  have h := congrArg ι hq
  rw [RingHom.map_sub, RingHom.map_mul] at h
  rw [strictUniformizer_coe_eq]
  exact eq_add_of_sub_eq' h

/-- Every element of the subring generated by the end ring and the constants is a constant plus
`t` times an element of that subring. -/
theorem exists_constant_add_mul {x : Kn} (hx : x ∈ 𝒮) :
    ∃ c ∈ unramifiedConstants k, ∃ y ∈ 𝒮, x = c + T * y := by
  induction hx using Subring.closure_induction with
  | mem x hx =>
    rcases hx with ⟨r, rfl⟩ | hx
    · obtain ⟨q, hq⟩ := exists_endRing_eq_add_mul k r
      exact ⟨_, endConstantHom_mem_unramifiedConstants k _, ι q, mem_closure_of_endRing k q, hq⟩
    · exact ⟨x, hx, 0, zero_mem _, by rw [mul_zero, add_zero]⟩
  | zero => exact ⟨0, zero_mem _, 0, zero_mem _, by rw [mul_zero, add_zero]⟩
  | one => exact ⟨1, one_mem _, 0, zero_mem _, by rw [mul_zero, add_zero]⟩
  | add x y _ _ hx hy =>
    obtain ⟨c₁, hc₁, y₁, hy₁, rfl⟩ := hx
    obtain ⟨c₂, hc₂, y₂, hy₂, rfl⟩ := hy
    exact ⟨c₁ + c₂, add_mem hc₁ hc₂, y₁ + y₂, add_mem hy₁ hy₂, by ring⟩
  | neg x _ hx =>
    obtain ⟨c, hc, y, hy, rfl⟩ := hx
    exact ⟨-c, neg_mem hc, -y, neg_mem hy, by ring⟩
  | mul x y _ _ hx hy =>
    obtain ⟨c₁, hc₁, y₁, hy₁, rfl⟩ := hx
    obtain ⟨c₂, hc₂, y₂, hy₂, rfl⟩ := hy
    exact ⟨c₁ * c₂, mul_mem hc₁ hc₂, y₁ * c₂ + c₁ * y₂ + T * y₁ * y₂,
      add_mem (add_mem (mul_mem hy₁ (mem_closure_of_mem_unramifiedConstants k hc₂))
        (mul_mem (mem_closure_of_mem_unramifiedConstants k hc₁) hy₂))
        (mul_mem (mul_mem (strictUniformizer_mem_closure k) hy₁) hy₂), by ring⟩

set_option maxHeartbeats 400000 in
/-- Every element of the maximal unramified subextension becomes an element of the subring
generated by the end ring and the constants after multiplication by a power of `t`. -/
theorem exists_pow_mul_mem_closure (z : Kn) : ∃ N : ℕ, T ^ N * z ∈ 𝒮 := by
  have hz : (z : endGenericClosure k) ∈
      Algebra.adjoin (endField k) (endConstants k : Set (endGenericClosure k)) := by
    rw [← IntermediateField.adjoin_toSubalgebra_of_isAlgebraic
      (fun x _ => Algebra.IsAlgebraic.isAlgebraic x)]
    exact z.2
  suffices H : ∀ x ∈ Algebra.adjoin (endField k) (endConstants k : Set (endGenericClosure k)),
      ∃ N : ℕ, ∃ s ∈ 𝒮, (s : endGenericClosure k) = (T : endGenericClosure k) ^ N * x by
    obtain ⟨N, s, hs, hsz⟩ := H _ hz
    refine ⟨N, ?_⟩
    have : s = T ^ N * z := Subtype.ext hsz
    rwa [← this]
  intro x hx
  induction hx using Algebra.adjoin_induction with
  | mem x hx =>
    exact ⟨0, ⟨x, IntermediateField.subset_adjoin _ _ hx⟩,
      mem_closure_of_mem_unramifiedConstants k ((mem_unramifiedConstants_iff k).mpr hx),
      by rw [pow_zero, one_mul]⟩
  | algebraMap r =>
    obtain ⟨M, hM⟩ := exists_pow_mul_mem_endRing k r
    refine ⟨M, ι ⟨_, hM⟩, mem_closure_of_endRing k _, ?_⟩
    change algebraMap (endField k) (endGenericClosure k)
        (((endUniformizer k .zero : endRing k) : endField k) ^ M * r) = _
    rw [map_mul, map_pow]
    rfl
  | add x y _ _ hx hy =>
    obtain ⟨N₁, s₁, hs₁, e₁⟩ := hx
    obtain ⟨N₂, s₂, hs₂, e₂⟩ := hy
    refine ⟨N₁ + N₂, T ^ N₂ * s₁ + T ^ N₁ * s₂,
      add_mem (mul_mem (pow_mem (strictUniformizer_mem_closure k) _) hs₁)
        (mul_mem (pow_mem (strictUniformizer_mem_closure k) _) hs₂), ?_⟩
    rw [IntermediateField.coe_add, IntermediateField.coe_mul, IntermediateField.coe_mul,
      IntermediateField.coe_pow, IntermediateField.coe_pow, e₁, e₂]
    ring
  | mul x y _ _ hx hy =>
    obtain ⟨N₁, s₁, hs₁, e₁⟩ := hx
    obtain ⟨N₂, s₂, hs₂, e₂⟩ := hy
    refine ⟨N₁ + N₂, s₁ * s₂, mul_mem hs₁ hs₂, ?_⟩
    rw [IntermediateField.coe_mul, e₁, e₂]
    ring

/-- An element of the generated subring lying in the maximal ideal is divisible by `t` in the
generated subring. -/
theorem exists_eq_mul_of_mem_maximalIdeal {x : endStrictRing k} (hxS : (x : Kn) ∈ 𝒮)
    (hxm : x ∈ maximalIdeal (endStrictRing k)) : ∃ y ∈ 𝒮, (x : Kn) = T * y := by
  obtain ⟨c, hc, y, hy, hxy⟩ := exists_constant_add_mul k hxS
  refine ⟨y, hy, ?_⟩
  by_contra hne
  have hc0 : c ≠ 0 := by
    rintro rfl
    exact hne (by rw [hxy, zero_add])
  let c' : endStrictRing k := ⟨c, mem_endStrictRing_of_mem_unramifiedConstants k hc⟩
  let y' : endStrictRing k := ⟨y, closure_le_endStrictRing k hy⟩
  have hcm : c' ∈ maximalIdeal (endStrictRing k) := by
    have : c' = x - strictUniformizer k * y' := by
      apply Subtype.ext
      change c = (x : Kn) - T * y
      rw [hxy]
      ring
    rw [this]
    exact sub_mem hxm (Ideal.mul_mem_right _ _ (strictUniformizer_mem_maximalIdeal k))
  exact (mem_maximalIdeal _ |>.mp hcm)
    (isUnit_of_mem_unramifiedConstants k hc (fun h => hc0 (congrArg Subtype.val h)))

set_option maxHeartbeats 400000 in
/-- An element of the strict end ring whose product with a power of `t` lies in the generated
subring lies in the generated subring itself. -/
theorem mem_closure_of_pow_mul_mem (N : ℕ) :
    ∀ x : endStrictRing k, T ^ N * (x : Kn) ∈ 𝒮 → (x : Kn) ∈ 𝒮 := by
  induction N with
  | zero =>
    intro x hx
    rwa [pow_zero, one_mul] at hx
  | succ N ih =>
    intro x hx
    have h1 : ((strictUniformizer k * x : endStrictRing k) : Kn) ∈ 𝒮 := by
      refine ih _ ?_
      have : T ^ N * ((strictUniformizer k * x : endStrictRing k) : Kn) = T ^ (N + 1) * x := by
        rw [Subring.coe_mul, pow_succ, mul_assoc]
      rw [this]
      exact hx
    obtain ⟨y, hy, hxy⟩ := exists_eq_mul_of_mem_maximalIdeal k h1
      (Ideal.mul_mem_right _ _ (strictUniformizer_mem_maximalIdeal k))
    rw [Subring.coe_mul] at hxy
    rw [mul_left_cancel₀ (strictUniformizer_coe_ne_zero k) hxy]
    exact hy

/-- **Generation.** The strict end ring is generated by the end ring and the constants. -/
theorem endStrictRing_eq_closure : endStrictRing k = 𝒮 := by
  refine le_antisymm (fun x hx => ?_) (closure_le_endStrictRing k)
  obtain ⟨N, hN⟩ := exists_pow_mul_mem_closure k x
  exact mem_closure_of_pow_mul_mem k N ⟨x, hx⟩ hN

/-- Every element of the strict end ring lies in the generated subring. -/
theorem mem_closure (x : endStrictRing k) : (x : Kn) ∈ 𝒮 := by
  rw [← endStrictRing_eq_closure k]
  exact x.2

/-- Every element of the maximal unramified subextension becomes an element of the strict end
ring after multiplication by a power of `t`. -/
theorem pow_mul_mem_endStrictRing (z : Kn) : ∃ N : ℕ, T ^ N * z ∈ endStrictRing k := by
  obtain ⟨N, hN⟩ := exists_pow_mul_mem_closure k z
  exact ⟨N, closure_le_endStrictRing k hN⟩

end Closure

section DVR

set_option maxHeartbeats 400000 in
/-- **The maximal ideal** of the strict end ring is generated by `t`. -/
theorem maximalIdeal_endStrictRing : maximalIdeal (endStrictRing k) = strictMaximalIdeal k := by
  refine le_antisymm (fun x hx => ?_) (Ideal.span_le.mpr
    (Set.singleton_subset_iff.mpr (strictUniformizer_mem_maximalIdeal k)))
  obtain ⟨y, hy, hxy⟩ := exists_eq_mul_of_mem_maximalIdeal k (mem_closure k x) hx
  exact Ideal.mem_span_singleton'.mpr ⟨⟨y, closure_le_endStrictRing k hy⟩,
    Subtype.ext (by rw [hxy, mul_comm]; rfl)⟩

/-- Every element of the maximal unramified subextension is a quotient of elements of the
strict end ring, with a power of `t` as denominator. -/
theorem exists_eq_div (z : Kn) :
    ∃ a b : endStrictRing k, b ≠ 0 ∧ z = (a : Kn) / (b : Kn) := by
  obtain ⟨N, hN⟩ := pow_mul_mem_endStrictRing k z
  refine ⟨⟨_, hN⟩, strictUniformizer k ^ N, pow_ne_zero _ (strictUniformizer_ne_zero k), ?_⟩
  have hT : T ^ N ≠ 0 := pow_ne_zero N (strictUniformizer_coe_ne_zero k)
  rw [SubmonoidClass.coe_pow]
  exact (mul_div_cancel_left₀ z hT).symm

/-- Every nonzero element of the strict end ring divides a power of `t`. -/
theorem exists_dvd_pow (x : endStrictRing k) (hx : x ≠ 0) :
    ∃ N : ℕ, x ∣ strictUniformizer k ^ N := by
  obtain ⟨N, hN⟩ := pow_mul_mem_endStrictRing k (x : Kn)⁻¹
  refine ⟨N, ⟨⟨_, hN⟩, Subtype.ext ?_⟩⟩
  have hne : (x : Kn) ≠ 0 := fun h => hx (Subtype.ext h)
  rw [SubmonoidClass.coe_pow, Subring.coe_mul]
  change T ^ N = (x : Kn) * (T ^ N * (x : Kn)⁻¹)
  rw [mul_left_comm, mul_inv_cancel₀ hne, mul_one]

set_option maxHeartbeats 800000 in
/-- A nonzero divisor of `t ^ N` in the strict end ring is associated to a power of `t`. -/
theorem associated_pow_of_dvd (N : ℕ) : ∀ x : endStrictRing k, x ≠ 0 →
    x ∣ strictUniformizer k ^ N → ∃ n : ℕ, Associated (strictUniformizer k ^ n) x := by
  induction N with
  | zero =>
    intro x _ hd
    rw [pow_zero] at hd
    exact ⟨0, by rw [pow_zero]; exact (associated_one_iff_isUnit.mpr (isUnit_of_dvd_one hd)).symm⟩
  | succ N ih =>
    intro x hx hd
    by_cases hu : IsUnit x
    · exact ⟨0, by rw [pow_zero]; exact (associated_one_iff_isUnit.mpr hu).symm⟩
    · have hm : x ∈ maximalIdeal (endStrictRing k) := (mem_maximalIdeal x).mpr hu
      rw [maximalIdeal_endStrictRing, strictMaximalIdeal, Ideal.mem_span_singleton'] at hm
      obtain ⟨y, rfl⟩ := hm
      have hy : y ≠ 0 := by
        rintro rfl
        exact hx (zero_mul _)
      have hd' : y ∣ strictUniformizer k ^ N := by
        rw [pow_succ] at hd
        exact (mul_dvd_mul_iff_right (strictUniformizer_ne_zero k)).mp hd
      obtain ⟨n, hn⟩ := ih y hy hd'
      exact ⟨n + 1, by rw [pow_succ]; exact hn.mul_right _⟩

/-- **The strict end ring is a discrete valuation ring** with uniformizer `t`. -/
instance isDiscreteValuationRing_endStrictRing : IsDiscreteValuationRing (endStrictRing k) :=
  IsDiscreteValuationRing.ofHasUnitMulPowIrreducibleFactorization
    ⟨strictUniformizer k, IsDiscreteValuationRing.irreducible_of_span_eq_maximalIdeal _
      (strictUniformizer_ne_zero k) (maximalIdeal_endStrictRing k), fun {x} hx => by
        obtain ⟨N, hN⟩ := exists_dvd_pow k x hx
        exact associated_pow_of_dvd k N x hx hN⟩

/-- The ideal `(t)` of the strict end ring is maximal. -/
instance strictMaximalIdeal_isMaximal : (strictMaximalIdeal k).IsMaximal := by
  rw [← maximalIdeal_endStrictRing k]
  exact maximalIdeal.isMaximal _

/-- The residue ring of the strict end ring is nontrivial. -/
instance strictResidueRing_nontrivial : Nontrivial (strictResidueRing k) :=
  Ideal.Quotient.nontrivial_iff.mpr (strictMaximalIdeal_isMaximal k).ne_top

end DVR

section Residue

/-- Reduction of the constants is injective, being a ring map out of a field. -/
theorem strictConstantsResidue_injective : Function.Injective (strictConstantsResidue k) :=
  (strictConstantsResidue k).injective

set_option maxHeartbeats 800000 in
/-- Every residue class of the strict end ring contains a constant. -/
theorem strictConstantsResidue_surjective : Function.Surjective (strictConstantsResidue k) := by
  intro y
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
  obtain ⟨c, hc, s, hs, hxs⟩ := exists_constant_add_mul k (mem_closure k x)
  refine ⟨⟨c, hc⟩, ?_⟩
  have h : strictConstantsHom k ⟨c, hc⟩ - x =
      strictUniformizer k * -⟨s, closure_le_endStrictRing k hs⟩ := by
    apply Subtype.ext
    rw [AddSubgroupClass.coe_sub, Subring.coe_mul, Subring.coe_neg, coe_strictConstantsHom_mk]
    change c - (x : Kn) = T * -s
    rw [hxs]
    ring
  change Ideal.Quotient.mk (strictMaximalIdeal k) (strictConstantsHom k ⟨c, hc⟩) =
    Ideal.Quotient.mk (strictMaximalIdeal k) x
  rw [Ideal.Quotient.eq, h]
  exact Ideal.mul_mem_right _ _ (Ideal.subset_span rfl)

/-- **Reduction of the constants** is a bijection onto the residue ring of the strict end
ring. -/
theorem strictConstantsResidue_bijective : Function.Bijective (strictConstantsResidue k) :=
  ⟨strictConstantsResidue_injective k, strictConstantsResidue_surjective k⟩

/-- The constants identified with the residue ring of the strict end ring. -/
def strictConstantsResidueEquiv : endConstants k ≃+* strictResidueRing k :=
  RingEquiv.ofBijective (strictConstantsResidue k) (strictConstantsResidue_bijective k)

/-- The identification of the constants with the residue ring is reduction. -/
@[simp] theorem strictConstantsResidueEquiv_apply (c : endConstants k) :
    strictConstantsResidueEquiv k c = strictConstantsResidue k c := rfl

/-- The constants form an algebraically closed field. -/
theorem isAlgClosed_endConstants [Finite k] : IsAlgClosed (endConstants k) :=
  IsAlgClosed.of_ringEquiv _ _ (constantsClosureEquiv k).symm

/-- **The strict end ring is strictly henselian** for a finite field `k`: its residue field is
identified with the algebraically closed field of constants. -/
instance isStrictlyHenselianLocalRing_endStrictRing [Finite k] :
    IsStrictlyHenselianLocalRing (endStrictRing k) :=
  { henselianLocalRing_endStrictRing k with
    isSepClosed_residueField := by
      let e : ResidueField (endStrictRing k) ≃+* endConstants k :=
        (Ideal.quotEquivOfEq (maximalIdeal_endStrictRing k)).trans
          (strictConstantsResidueEquiv k).symm
      have := isAlgClosed_endConstants k
      have : IsAlgClosed (ResidueField (endStrictRing k)) :=
        IsAlgClosed.of_ringEquiv _ _ e.symm
      infer_instance }

end Residue

section Galois

variable {k}

/-- The restriction of `σ` maps the constant `c` to the constant `σ c`. -/
theorem strictRingGalois_strictConstantsHom (σ : Gal(endGenericClosure k/endField k))
    (c : endConstants k) :
    strictRingGalois σ (strictConstantsHom k c) =
      strictConstantsHom k ⟨σ c, galois_mem_endConstants σ c.2⟩ :=
  rfl

/-- Reduction intertwines the action on the constants with the residue automorphism. -/
theorem strictResidueGalois_strictConstantsResidue (σ : Gal(endGenericClosure k/endField k))
    (c : endConstants k) :
    strictResidueGalois σ (strictConstantsResidue k c) =
      strictConstantsResidue k ⟨σ c, galois_mem_endConstants σ c.2⟩ := by
  change ((strictResidueGalois σ).comp (strictResidue k)) (strictConstantsHom k c) = _
  rw [strictResidueGalois_comp]
  rfl

end Galois

end Langlands.Henniart.Laumon
