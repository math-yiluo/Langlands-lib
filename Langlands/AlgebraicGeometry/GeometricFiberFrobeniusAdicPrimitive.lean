import Langlands.MathlibBase
import Langlands.AlgebraicGeometry.GeometricFiberFrobeniusTorsionPrimitive
import WeilConjectures.NumberTheory.Padics.IntegersModPow
import WeilConjectures.SixFunctors.ProEtale.Adic.ConstantSheafColimit

/-! # Continuous ℓ-adic Frobenius primitives on a split geometric fibre -/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory PadicAlgCl Topology

namespace Langlands.ProEtale

variable {k : Type u} [Field k] [Fintype k] {X : Scheme.{u}} (t : X ⟶ Spec (.of k))
  (s : X ⟶ t.geometricFiber) (hs : s ≫ t.geometricFiberProj = 𝟙 X)
  (ℓ : ℕ) [Fact ℓ.Prime]

/-- Every locally finite continuous `ℓ`-adic function has a Frobenius primitive vanishing on `s`. -/
def GeometricFiberFrobeniusAdicPrimitive : Prop :=
  ∀ a : locallyFiniteFunctions ℓ t.geometricFiber, ∃ b : locallyFiniteFunctions ℓ t.geometricFiber,
    (∀ x, b.1 (s x) = 0) ∧ ∀ x, b.1 (t.geometricGaloisFrobenius.asIso.hom x) - b.1 x = a.1 x

variable [CompactSpace X] [QuasiSeparatedSpace X]

include hs

/-- A continuous function with values in the integers of a finite `ℓ`-adic field has a
continuous Frobenius primitive normalized on `s`. -/
theorem exists_continuousMap_primitive_integers (E : Type) [Field E] [Algebra ℚ_[ℓ] E]
    [Algebra E (PadicAlgCl ℓ)] [IsScalarTower ℚ_[ℓ] E (PadicAlgCl ℓ)]
    [FiniteDimensional ℚ_[ℓ] E] :
    letI := normedFieldOfAlgebra ℓ E
    ∀ a : C(t.geometricFiber, integers ℓ E), ∃ b : C(t.geometricFiber, integers ℓ E),
      (∀ x, b (s x) = 0) ∧ ∀ x, b (t.geometricGaloisFrobenius.asIso.hom x) - b x = a x := by
  let := normedFieldOfAlgebra ℓ E
  intro a
  let red (n : ℕ) := integersModPowMk ℓ E n
  let aN (n : ℕ) : LocallyConstant t.geometricFiber (integersModPow ℓ E n) :=
    ⟨red n ∘ a, (IsLocallyConstant.iff_continuous _).mpr
      ((continuous_integersModPowMk ℓ E n).comp a.continuous)⟩
  have hkill (n : ℕ) (x : t.geometricFiber) : (ℓ ^ n) • aN n x = 0 := by
    have h : (ℓ : integersModPow ℓ E n) ^ n = 0 := by
      rw [← map_natCast (red n), ← map_pow]
      exact Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self _)
    rw [nsmul_eq_mul, Nat.cast_pow, h, zero_mul]
  have hl : ℓ ≠ 0 := (Fact.out : ℓ.Prime).ne_zero
  choose b hb₀ hb using fun n ↦
    exists_locallyConstant_primitive_geometricFiber t s hs (ℓ ^ n) (pow_ne_zero n hl) (aN n) (hkill n)
  let down := integersModPowTransition ℓ E
  have hdown (n : ℕ) (x : integers ℓ E) : down n (red (n + 1) x) = red n x :=
    DFunLike.congr_fun (integersModPowTransition_comp ℓ E n) x
  have hcompat (n : ℕ) : (b (n + 1)).map (down n) = b n := by
    refine locallyConstant_primitive_unique t s hs (a := aN n) (b := (b (n + 1)).map (down n))
      (c := b n) ?_ (hb₀ n) ?_ (hb n)
    · intro x
      change down n (b (n + 1) (s x)) = 0
      rw [hb₀, map_zero]
    · intro x
      change down n (b (n + 1) (t.geometricGaloisFrobenius.asIso.hom x)) -
        down n (b (n + 1) x) = red n (a x)
      rw [← map_sub, hb]
      exact hdown n (a x)
  choose lift hlift using fun x : t.geometricFiber ↦
    exists_integersModPowMk_eq ℓ E (fun n ↦ b n x)
      (fun n ↦ congrArg (fun c : LocallyConstant t.geometricFiber (integersModPow ℓ E n) ↦ c x)
        (hcompat n))
  have hcont : Continuous lift := by
    apply (isInducing_integersModPowMk ℓ E).continuous_iff.mpr
    exact continuous_pi fun n ↦ by
      change Continuous (fun x ↦ integersModPowMk ℓ E n (lift x))
      simp only [hlift]
      exact (b n).isLocallyConstant.continuous
  refine ⟨⟨lift, hcont⟩, ?_, ?_⟩
  · intro x
    apply integersModPowMk_injective ℓ E
    intro n
    change integersModPowMk ℓ E n (lift (s x)) = _
    rw [hlift, hb₀, map_zero]
  · intro x
    apply integersModPowMk_injective ℓ E
    intro n
    change integersModPowMk ℓ E n (lift (t.geometricGaloisFrobenius.asIso.hom x) - lift x) = _
    rw [map_sub, hlift, hlift, hb]
    rfl

/-- Locally finite `ℓ`-adic functions on a split geometric fibre admit normalized
continuous Frobenius primitives over the same finite coefficient field. -/
theorem exists_locallyFiniteFunctions_primitive_geometricFiber :
    GeometricFiberFrobeniusAdicPrimitive t s ℓ := by
  intro a
  have : CompactSpace t.geometricFiber :=
    QuasiCompact.compactSpace_of_compactSpace t.geometricFiberProj
  obtain ⟨E, hE, haE⟩ := mem_finiteIntermediateFieldValued_of_mem_locallyFiniteFunctions a.2
  let := normedFieldOfAlgebra ℓ E
  obtain ⟨B, hB, hBa⟩ := (isCompact_range a.1.continuous).isBounded.exists_pos_norm_le
  obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one (inv_pos.mpr hB) (inv_prime_lt_one ℓ)
  let c : PadicAlgCl ℓ := (ℓ : PadicAlgCl ℓ) ^ m
  have hc : c ≠ 0 := pow_ne_zero m (Nat.cast_ne_zero.mpr (Fact.out : ℓ.Prime).ne_zero)
  have hcE : c ∈ E := pow_mem (E.natCast_mem ℓ) m
  have hnormℓ : ‖(ℓ : PadicAlgCl ℓ)‖ = (ℓ : ℝ)⁻¹ := by
    simpa only [Algebra.algebraMap_self_apply] using norm_algebraMap_natCast_self ℓ (PadicAlgCl ℓ)
  let scaled (x : t.geometricFiber) : E := ⟨c * a.1 x, E.mul_mem hcE (haE x)⟩
  have hscaled : Continuous scaled := (continuous_const.mul a.1.continuous).subtype_mk _
  have hint (x : t.geometricFiber) : scaled x ∈ integers ℓ E := by
    rw [mem_integers_iff, ← NNReal.coe_le_coe, coe_nnnorm, NNReal.coe_one]
    change ‖c * a.1 x‖ ≤ 1
    rw [norm_mul]
    have hnormc : ‖c‖ = (ℓ : ℝ)⁻¹ ^ m := by
      dsimp only [c]
      rw [norm_pow, hnormℓ]
    calc
      ‖c‖ * ‖a.1 x‖ ≤ ‖c‖ * B :=
        mul_le_mul_of_nonneg_left (hBa _ ⟨x, rfl⟩) (norm_nonneg c)
      _ ≤ B⁻¹ * B := mul_le_mul_of_nonneg_right (hnormc.trans_le hm.le) hB.le
      _ = 1 := inv_mul_cancel₀ hB.ne'
  let aInt : C(t.geometricFiber, integers ℓ E) :=
    ⟨fun x ↦ ⟨scaled x, hint x⟩, hscaled.subtype_mk hint⟩
  obtain ⟨b, hb₀, hb⟩ := exists_continuousMap_primitive_integers t s hs ℓ E aInt
  let out (x : t.geometricFiber) : PadicAlgCl ℓ := c⁻¹ * ((b x : E) : PadicAlgCl ℓ)
  have hout : Continuous out := continuous_const.mul
    (continuous_subtype_val.comp (continuous_subtype_val.comp b.continuous))
  have houtE (x : t.geometricFiber) : out x ∈ E :=
    E.mul_mem (E.inv_mem hcE) (b x : E).2
  refine ⟨⟨⟨out, hout⟩, finiteIntermediateFieldValued_le_locallyFiniteFunctions ℓ _
    ⟨E, hE, houtE⟩⟩, ?_, ?_⟩
  · intro x
    change c⁻¹ * ((b (s x) : E) : PadicAlgCl ℓ) = 0
    rw [hb₀]
    exact mul_zero _
  · intro x
    have he := congrArg (fun z : integers ℓ E ↦ ((z : E) : PadicAlgCl ℓ)) (hb x)
    change ((b (t.geometricGaloisFrobenius.asIso.hom x) : E) : PadicAlgCl ℓ) -
        ((b x : E) : PadicAlgCl ℓ) = c * a.1 x at he
    change out (t.geometricGaloisFrobenius.asIso.hom x) - out x = _
    dsimp only [out]
    rw [← mul_sub, he, ← mul_assoc, inv_mul_cancel₀ hc, one_mul]

end Langlands.ProEtale
