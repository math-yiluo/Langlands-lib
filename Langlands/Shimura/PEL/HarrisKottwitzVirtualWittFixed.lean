import Langlands.Geometry.FormalGroup.DieudonneRationalRealization
import Langlands.BaseChange.Unitary.SimilitudeTwistedDescent.CyclicEtale
import Mathlib.FieldTheory.Finite.Basic

/-! # The periodic scalars of rational Witt Frobenius -/

noncomputable section

open scoped TensorProduct
open Langlands.BaseChange Langlands.DieudonneModule

namespace Langlands.Shimura.PEL.KottwitzPointCount.VirtualWitt

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000

section Cyclic

variable {F J L : Type*} [Field F] [Field J] [Algebra F J] [Field L]
    {r : ℕ} (f : J ≃ₐ[F] J) (hf : IsCyclicAlgebra f r)
    (s : L ≃+* L) (i : J →+* L) (hi : ∀ a, i (f a) = s (i a))
    (hs : ∀ z, s z = z → z ∈ i.range)

include hi in
private theorem compatible_pow (a : J) (n : ℕ) : i ((f ^ n) a) = (s ^ n) (i a) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [pow_succ', pow_succ']; exact (hi _).trans (congrArg s ih)

include hs hi hf in
private theorem cyclic_descent (z : L) : z ∈ i.range ↔ s^[r] z = z := by
  rw [← RingAut.coe_pow]
  have hr (a : J) : (s ^ r) (i a) = i a := by rw [← compatible_pow f s i hi, hf.pow_eq_one]; rfl
  constructor
  · rintro ⟨a, rfl⟩
    exact hr a
  · intro hz
    have htrace (b : J) : (∑ n : Fin r, i ((f ^ n.val) b) * (s ^ n.val) z) ∈ i.range := by
      let g (n : ℕ) := (s ^ n) (i b * z)
      have hg (n : ℕ) : s (g n) = g (n + 1) := by unfold g; rw [pow_succ']; rfl
      have he : g r = g 0 := by
        change (s ^ r) (i b * z) = i b * z
        rw [map_mul, hr, show (s ^ r) z = z from hz]
      simp_rw [compatible_pow f s i hi, ← map_mul]
      apply hs
      change s (∑ n : Fin r, g n.val) = ∑ n : Fin r, g n.val
      rw [Fin.sum_univ_eq_sum_range, map_sum]
      simp_rw [hg]
      have hsum := Finset.sum_range_succ' g r
      rw [Finset.sum_range_succ, he] at hsum
      exact (add_right_cancel hsum).symm
    let l := cyclicTensorHom f r
    have hl (x : J ⊗[F] J) : (∑ n : Fin r, i (l x n) * (s ^ n.val) z) ∈ i.range := by
      induction x using TensorProduct.inductionOn with
      | add x y hx hy =>
        simp only [map_add, Pi.add_apply, add_mul, Finset.sum_add_distrib]
        exact i.range.add_mem hx hy
      | tmul a b =>
        simp only [l, cyclicTensorHom_tmul, map_mul, mul_assoc, ← Finset.mul_sum]
        exact i.range.mul_mem ⟨a, rfl⟩ (htrace b)
    let zero : Fin r := ⟨0, hf.pos⟩
    obtain ⟨x, hx⟩ := hf.surjective_cyclicTensorHom (Pi.single zero (1 : J))
    have h := hl x
    rw [Finset.sum_eq_single zero] at h
    · simpa only [l, hx, Pi.single_eq_same, map_one, one_mul, zero, pow_zero, RingAut.one_apply] using h
    · intro n _ hn
      simp [l, hx, Pi.single_eq_of_ne hn]
    · simp

end Cyclic

variable (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [CharP k p] [PerfectRing k p]
local notation "W" => WittVector p k
local notation "QW" => FractionRing (WittVector p k)
local notation "σ" => WittVector.FractionRing.frobenius p k
local notation "pad" => padicToWittFraction p k

omit [PerfectRing k p] in
private theorem integral_fixed (x : W) (hx : WittVector.frobenius x = x) :
    ∃ a : ℤ_[p], padicToWitt p k a = x := by
  let j := ZMod.castHom (dvd_refl p) k
  have h (n : ℕ) : ∃ t : ZMod p, j t = x.coeff n := by
    have h₀ : x.coeff n ∈ (⊥ : Subfield k) := by
      apply (Subfield.mem_bot_iff_pow_eq_self k p).mpr
      rw [← WittVector.coeff_frobenius_charP, hx]
    exact (bot_le : (⊥ : Subfield k) ≤ j.fieldRange) h₀
  choose a ha using h
  refine ⟨WittVector.toPadicInt p (WittVector.mk p a), ?_⟩
  have he : WittVector.fromPadicInt p (WittVector.toPadicInt p (WittVector.mk p a)) = WittVector.mk p a :=
    WittVector.fromPadicInt_comp_toPadicInt_ext p _
  simp only [padicToWitt, RingHom.comp_apply, he]
  apply WittVector.ext
  intro n
  rw [WittVector.map_coeff, WittVector.coeff_mk]
  exact ha n

theorem fixed (x : QW) (hx : σ x = x) : ∃ a : ℚ_[p], pad a = x := by
  obtain ⟨⟨a, b, hb⟩, hab⟩ := IsLocalization.surj (nonZeroDivisors W) x
  obtain ⟨m, u, hu⟩ := WittVector.exists_eq_pow_p_mul' b (nonZeroDivisors.ne_zero hb)
  let y := a * u.inv
  let j := algebraMap W QW
  have hxy : x * (p : QW) ^ m = j y := by
    change x * j b = j a at hab
    rw [hu, map_mul, map_pow, map_natCast, ← mul_assoc] at hab
    unfold y
    rw [map_mul, ← hab, mul_assoc, ← map_mul, Units.val_inv, map_one, mul_one]
  have hy : WittVector.frobenius y = y := by
    have h : σ (j y) = j y := by rw [← hxy, map_mul, map_pow, map_natCast, hx]
    apply IsFractionRing.injective W QW
    exact (IsFractionRing.ringEquivOfRingEquiv_algebraMap (WittVector.frobeniusEquiv p k) y).symm.trans h
  obtain ⟨t, ht⟩ := integral_fixed p k y hy
  refine ⟨algebraMap ℤ_[p] ℚ_[p] t / (p : ℚ_[p]) ^ m, ?_⟩
  rw [map_div₀, map_pow, map_natCast, padicToWittFraction_algebraMap, div_eq_iff
    (pow_ne_zero _ (WittVector.FractionRing.p_nonzero p k)), hxy]
  exact congrArg j ht

variable {J : Type} [Field J] [Algebra ℚ_[p] J] {r : ℕ} (f : J ≃ₐ[ℚ_[p]] J)

/-- Coefficient data for a rational Witt frame of period `r`. -/
structure PeriodicEmbedding (r : ℕ) where
  embedding : J →+* QW
  scalars : ∀ a : ℚ_[p], embedding (algebraMap ℚ_[p] J a) = pad a
  equivariant : ∀ a, embedding (f a) = σ (embedding a)
  periodic : ∀ z, z ∈ embedding.range ↔ (σ)^[r] z = z

/-- The periodicity condition follows from equivariance for a cyclic field
of the specified degree. -/
def ofEquivariant (hf : IsCyclicAlgebra f r) (i : J →+* QW)
    (hbase : ∀ a : ℚ_[p], i (algebraMap ℚ_[p] J a) = pad a)
    (hi : ∀ a, i (f a) = σ (i a)) : PeriodicEmbedding p k f r :=
  ⟨i, hbase, hi, cyclic_descent f hf (σ) i hi (by
    intro z hz
    obtain ⟨a, ha⟩ := fixed p k z hz
    exact ⟨_, (hbase a).trans ha⟩)⟩

end Langlands.Shimura.PEL.KottwitzPointCount.VirtualWitt
