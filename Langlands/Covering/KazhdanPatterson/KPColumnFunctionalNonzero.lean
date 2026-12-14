import Langlands.Covering.KazhdanPatterson.KPColumnFunctional
import Langlands.AllField.Group.GL.MirabolicTailConullProof
import Langlands.AllField.Representation.RankinSelberg.AdjacentRankDoubleIntegral

/-! # A nonzero standard column functional after translation -/

noncomputable section

namespace Langlands.KazhdanPatterson.MirabolicRank

open MeasureTheory HarmonicAnalysis Filter GeneralLinear.Mirabolic
open AllField.RankinSelberg.AdjacentDoubleIntegral (integral_mulVec)
open scoped _root_.Topology Matrix

variable {F : Type} [Field F] [TopologicalSpace F] [ValuativeRel F]
  [IsNonarchimedeanLocalField F] {m : ℕ}

/-- The standard column character is the character of the last entry. -/
def lastCharacter (ψ : UnitaryAdditiveCharacter F) (m : ℕ) : AddChar (Fin (m+1) → F) ℂ :=
  ψ.complex.compAddMonoidHom (Pi.evalAddMonoidHom (fun _ : Fin (m+1) => F) (Fin.last m))

omit [ValuativeRel F] [IsNonarchimedeanLocalField F] in
theorem continuous_lastCharacter (ψ : UnitaryAdditiveCharacter F) (m : ℕ) :
    Continuous (lastCharacter ψ m) := ψ.continuous_complex.comp (continuous_apply _)

omit [ValuativeRel F] [IsNonarchimedeanLocalField F] in
theorem lastCharacter_ne_one (ψ : UnitaryAdditiveCharacter F) (m : ℕ) :
    lastCharacter ψ m ≠ 1 := by
  intro h
  exact ψ.complex_ne_one (AddChar.ext _ _ fun a => DFunLike.congr_fun h (fun _ => a))

private local instance : MeasurableSpace F := borel F
private local instance : BorelSpace F := ⟨rfl⟩

/-- Nonvanishing of the Fourier transform away from the zero row. -/
theorem exists_nonzero_frequency (ψ : UnitaryAdditiveCharacter F)
    (μ : Measure (Fin (m+1) → F)) [μ.IsAddHaarMeasure] {f : (Fin (m+1) → F) → ℂ}
    (hf : f ∈ schwartzBruhatSubmodule (Fin (m+1) → F)) (h0 : f 0 ≠ 0) :
    ∃ y : Fin (m+1) → F, y ≠ 0 ∧ (∫ c, ψ.complex (-(y ⬝ᵥ c)) * f c ∂μ) ≠ 0 := by
  have := GeneralLocalField.secondCountableTopology F
  have he := isSelfDualBicharacter_rowPairing ψ (m+1)
  let e := fun y c : Fin (m+1) → F => ψ.complex (rowPairing y c)
  let g := bicharacterFourier μ e f
  have hg : IsLocallyConstant g := (bicharacterFourier_mem μ he hf).1
  obtain ⟨C,hC,hi⟩ := exists_pos_bicharacterFourier_bicharacterFourier μ he
  have hn : ∃ y, y ≠ 0 ∧ g y ≠ 0 := by
    by_contra! hz
    have hc : Continuous (fun t : F => fun _ : Fin (m+1) => t) := continuous_pi fun _ => continuous_id
    have hh : ∀ᶠ t : F in 𝓝 0, g (fun _ => t) = g 0 :=
      (hc.tendsto 0).eventually (hg.eventually_eq 0)
    obtain ⟨t,ht,ht0⟩ := AllField.GeneralLinear.padic_exists_ne_zero_mem_nhds_zero
      (LocalFieldData.ofInstances F) _ hh
    have hz0 : g 0 = 0 := ht.symm.trans (hz _ fun h => ht0 (congrFun h 0))
    have heq : g = 0 := funext fun y => (eq_or_ne y 0).elim (fun hy => (congrArg g hy).trans hz0) (hz y)
    have h := hi f hf 0
    change bicharacterFourier μ e g 0 = _ at h
    rw [heq, neg_zero] at h
    exact (mul_ne_zero (show (C : ℂ) ≠ 0 by exact_mod_cast hC.ne') h0)
      (h.symm.trans (by simp [bicharacterFourier]))
  obtain ⟨y,hy,hy'⟩ := hn
  refine ⟨-y,neg_ne_zero.mpr hy,?_⟩
  simp_rw [neg_dotProduct, neg_neg]
  exact hy'

/-- Detecting a column difference is enough for some translate of the original
functional to give a nonzero standard Fourier functional. -/
def KPColumnFunctionalNonzeroStatement : Prop :=
  ∀ (F : Type) [Field F] [TopologicalSpace F] [ValuativeRel F] [IsNonarchimedeanLocalField F]
    (m : ℕ) (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
    (V : Type) [AddCommGroup V] [Module ℂ V]
    (C : Cover F (m+1) E) (ρ : Representation ℂ E V) (ℓ : Module.Dual ℂ V)
    (ν : AdditiveHaarMeasure F) (ψ : UnitaryAdditiveCharacter F),
    IsSmooth ρ → (∀ᶠ g in 𝓝 (1 : E), ∀ v, ℓ (ρ g v) = ℓ v) →
    (∃ d v, ℓ (ρ (C.shift d) v) ≠ ℓ v) →
    ∃ (g : E) (L : Module.Dual ℂ V), L ≠ 0 ∧
      (∀ a v, L (ρ (C.shift a) v) = lastCharacter ψ m a * L v) ∧
      ∀ d v, columnIntegral C ρ (ℓ.comp (ρ g)) (rowMeasure ν (m+1)) (lastCharacter ψ m)
        (ρ (C.shift d) v - v) = (lastCharacter ψ m d - 1) * L v

set_option maxHeartbeats 800000 in
theorem kpColumnFunctionalNonzero : KPColumnFunctionalNonzeroStatement := by
  intro F _ _ _ _ m E _ _ _ V _ _ C ρ ℓ ν ψ hρ hℓ hd
  have := GeneralLocalField.secondCountableTopology F
  obtain ⟨d,v,hd⟩ := hd
  let w := ρ (C.shift d) v - v
  have hs := kpColumnDifferenceSupport F m E V C ρ ℓ hρ hℓ 1 d v
  rw [map_one, Module.End.one_apply] at hs
  obtain ⟨y,hy,hint⟩ := exists_nonzero_frequency ψ (rowMeasure ν (m+1)) hs
    (by simpa only [C.shift_zero, map_one, Module.End.one_apply, map_sub, ne_eq, sub_eq_zero] using hd)
  obtain ⟨A,hA,-⟩ := exists_lastRow_of_support (m := 0) y hy (by simp) (Nat.succ_pos _)
  obtain ⟨b,hb⟩ := C.surjective_proj (levi A)
  have he : C.linearPart b = A := by change projection (C.proj b) = A; rw [hb, projection_levi]
  let ℓ' := ℓ.comp (ρ b⁻¹)
  have hℓ' : ∀ᶠ g in 𝓝 (1 : E), ∀ v, ℓ' (ρ g v) = ℓ' v := by
    have hc : Continuous (fun g : E => b⁻¹ * g * b) := by fun_prop
    have ht : Tendsto (fun g : E => b⁻¹ * g * b) (𝓝 1) (𝓝 1) := by simpa using hc.tendsto 1
    filter_upwards [ht.eventually hℓ] with g hg v
    simpa only [ℓ', LinearMap.comp_apply, ← Module.End.mul_apply, ← map_mul, mul_inv_cancel_right]
      using hg (ρ b⁻¹ v)
  obtain ⟨L,⟨hL,hJ⟩,-⟩ := kpColumnFunctional F m E V C ρ ℓ' (rowMeasure ν (m+1))
    (lastCharacter ψ m) hρ hℓ' (continuous_lastCharacter ψ m) (lastCharacter_ne_one ψ m)
  refine ⟨b⁻¹,L,?_,hL,hJ⟩
  intro hz
  have hzero := hJ (A.val *ᵥ d) (ρ b v)
  rw [hz, LinearMap.zero_apply, mul_zero, ← he, ← C.shift_action, ← map_sub] at hzero
  let f := fun t => lastCharacter ψ m (-t) * ℓ' (ρ (C.shift t) (ρ b w))
  have hcomp (c : Fin (m+1) → F) : f (A.val *ᵥ c) = ψ.complex (-(y ⬝ᵥ c)) * ℓ (ρ (C.shift c) w) := by
    have hh : (A.val *ᵥ c) (Fin.last m) = y ⬝ᵥ c := by rw [← hA]; rfl
    change ψ.complex (-(A.val *ᵥ c) (Fin.last m)) * ℓ (ρ b⁻¹ (ρ (C.shift (A.val *ᵥ c)) (ρ b w))) = _
    rw [hh, ← he, ← C.shift_action, ← Module.End.mul_apply, ← map_mul, inv_mul_cancel,
      map_one, Module.End.one_apply]
  have h := integral_mulVec F ν A f
  change (∫ t, f t ∂rowMeasure ν (m+1)) = 0 at hzero
  simp_rw [hcomp, hzero, smul_zero] at h
  exact hint h

end Langlands.KazhdanPatterson.MirabolicRank
