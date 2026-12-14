import Langlands.Covering.KazhdanPatterson.KPColumnFrequencyBound

/-! # Descent of the square bound to the smaller mirabolic -/

noncomputable section

namespace Langlands.KazhdanPatterson.MirabolicRank

open MeasureTheory HarmonicAnalysis Filter GeneralLinear.Mirabolic ValuativeRel
open RankinSelberg (lastRow lastRow_image_mem_nhds)
open scoped _root_.Topology Matrix ENNReal NNReal

variable {F : Type} [Field F] [TopologicalSpace F] [ValuativeRel F]
  [IsNonarchimedeanLocalField F] {m : ℕ}
  {E : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
  {V : Type} [AddCommGroup V] [Module ℂ V]

private local instance : MeasurableSpace F := borel F
private local instance : BorelSpace F := ⟨rfl⟩

variable (C : Cover F (m+1) E) (ρ : Representation ℂ E V) (ℓ L : Module.Dual ℂ V)
  (ν : AdditiveHaarMeasure F) (ψ : UnitaryAdditiveCharacter F)

omit [IsTopologicalGroup E] in
private theorem lastRow_stabilizer_nhds (hℓ : ∀ᶠ g in 𝓝 (1 : E), ∀ v, ℓ (ρ g v) = ℓ v) :
    {y | ∃ k : E, (∀ v, ℓ (ρ k v) = ℓ v) ∧ valuation F (C.linearPart k).val.det = 1 ∧
      lastRow (C.linearPart k) = y} ∈ 𝓝 (lastRow (1 : GeneralLinear (m+1) F)) := by
  have ht : Tendsto C.linearPart (𝓝 1) (𝓝 1) := by
    have hc : Continuous C.linearPart := continuous_projection.comp C.continuous_proj
    simpa using hc.tendsto 1
  obtain ⟨U,hU,ho,h1⟩ := mem_nhds_iff.mp (hℓ.and (ht.eventually (eventually_det_unit F (m+1))))
  have he : IsOpen (levi ⁻¹' (C.proj '' U)) := (C.isOpenMap_proj _ ho).preimage continuous_levi
  have hf : 1 ∈ levi ⁻¹' (C.proj '' U) := ⟨1,h1,by rw [map_one,map_one]⟩
  refine mem_of_superset (lastRow_image_mem_nhds he hf) ?_
  rintro _ ⟨A,⟨k,hk,hA⟩,rfl⟩
  exact ⟨k,(hU hk).1,(hU hk).2,congrArg lastRow ((congrArg projection hA).trans (projection_levi A))⟩

omit [IsTopologicalGroup E] in
private theorem predecessor_integral (hJ : ∀ d v,
    columnIntegral C ρ ℓ (rowMeasure ν (m+1)) (lastCharacter ψ m)
      (ρ (C.shift d) v - v) = (lastCharacter ψ m d - 1) * L v)
    (k : E) (hfix : ∀ v, ℓ (ρ k v) = ℓ v) (hu : valuation F (C.linearPart k).val.det = 1)
    (g : C.predecessorSubgroup) (d : Fin (m+1) → F) (v : V) :
    columnIntegral C ρ ℓ (rowMeasure ν (m+1)) (frequencyCharacter ψ (lastRow (C.linearPart k)))
      (ρ (k⁻¹ * g.val) (ρ (C.shift d) v - v)) =
        (lastCharacter ψ m d - 1) * L (ρ g.val v) := by
  rw [← columnIntegral_translate C ρ ℓ ν k hfix hu (lastCharacter ψ m) _ (fun c => rfl),
    ← Module.End.mul_apply, ← map_mul, mul_inv_cancel_left, map_sub, C.shift_action, hJ,
    C.lastCharacter_predecessor]

set_option maxHeartbeats 800000 in
/-- The standard column difference formula transports the square bound to the
predecessor when the kernel acts by unitary scalars. -/
theorem columnFunctional_hasSquareBound (hρ : IsSmooth ρ)
    (hℓ : ∀ᶠ g in 𝓝 (1 : E), ∀ v, ℓ (ρ g v) = ℓ v)
    (hk : HasUnitaryKernel C ρ) (hs : HasSquareBound C ρ ℓ)
    (hJ : ∀ d v, columnIntegral C ρ ℓ (rowMeasure ν (m+1)) (lastCharacter ψ m)
      (ρ (C.shift d) v - v) = (lastCharacter ψ m d - 1) * L v) :
    HasSquareBound C.predecessor (ρ.comp C.predecessorSubgroup.subtype) L := by
  intro v N hN t
  obtain ⟨d,hd⟩ : ∃ d, lastCharacter ψ m d ≠ 1 := by
    by_contra! h
    exact lastCharacter_ne_one ψ m (AddChar.ext _ _ h)
  obtain ⟨W,hW,hsub⟩ := (mem_nhds_induced
    (Subtype.val : GeneralLinear.mirabolic m F → GeneralLinear (m+1) F) 1 N).mp hN
  obtain ⟨_,⟨k,hfix,hu,rfl⟩,B,hB,hb⟩ := kpColumnFrequencyBound F m E V C ρ ℓ ν ψ hρ hℓ hk hs
    d v W hW t _ _ (lastRow_stabilizer_nhds C ρ ℓ hℓ)
  have hsize : C.size k = 1 := by
    apply NNReal.eq
    exact ((LocalFieldData.ofInstances F).normalizedAbs_eq_one_iff_valuation_eq_one _).mpr hu
  let a := (lastCharacter ψ m d - 1)⁻¹
  refine ⟨‖a‖ₑ ^ 2 * B, ENNReal.mul_ne_top (ENNReal.pow_ne_top (by finiteness)) hB,
    fun ι _ g hg hsep => ?_⟩
  let b (i : ι) := k⁻¹ * (g i).val
  have hbsize (i : ι) : C.size (b i) = t := by
    have he := C.size_mul k (b i)
    rw [hsize, one_mul, show k * b i = (g i).val from mul_inv_cancel_left _ _,
      C.size_predecessor, hg] at he
    exact he.symm
  have hbsep (i j : ι) (h : (C.linearPart (b i))⁻¹ * C.linearPart (b j) ∈ W) : i = j := by
    apply hsep
    apply hsub
    change (C.predecessor.proj (g i)).val⁻¹ * (C.predecessor.proj (g j)).val ∈ W
    simpa only [b, map_mul, mul_inv_rev, mul_assoc, inv_mul_cancel_left,
      C.linearPart_predecessor] using h
  have h := mul_le_mul_right (hb ι b hbsize hbsep) (‖a‖ₑ ^ 2)
  rw [Finset.mul_sum] at h
  refine le_trans (le_of_eq (Finset.sum_congr rfl fun i _ => ?_)) h
  unfold b a
  rw [← mul_pow, ← enorm_mul,
    predecessor_integral C ρ ℓ L ν ψ hJ k hfix hu (g i), inv_mul_cancel_left₀ (sub_ne_zero.mpr hd)]
  rfl

/-- A nonzero smooth dual vector with the square bound gives a nonzero
standard column functional smooth and square bounded on the predecessor. -/
def KPColumnFunctionalBoundStatement : Prop :=
  ∀ (F : Type) [Field F] [TopologicalSpace F] [ValuativeRel F] [IsNonarchimedeanLocalField F]
    (m : ℕ) (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
    (V : Type) [AddCommGroup V] [Module ℂ V]
    (C : Cover F (m+1) E) (ρ : Representation ℂ E V) (ℓ : Module.Dual ℂ V)
    (_ν : AdditiveHaarMeasure F) (ψ : UnitaryAdditiveCharacter F),
    IsSmooth ρ → (∀ᶠ g in 𝓝 (1 : E), ∀ v, ℓ (ρ g v) = ℓ v) →
    HasUnitaryKernel C ρ → HasSquareBound C ρ ℓ → ℓ ≠ 0 →
    ∃ L : Module.Dual ℂ V, L ≠ 0 ∧
      (∀ a v, L (ρ (C.shift a) v) = lastCharacter ψ m a * L v) ∧
      (∀ᶠ g in 𝓝 (1 : C.predecessorSubgroup), ∀ v, L (ρ g.val v) = L v) ∧
      HasSquareBound C.predecessor (ρ.comp C.predecessorSubgroup.subtype) L ∧
      (∀ v, (∀ g, ℓ (ρ g v) = 0) → L v = 0)

theorem kpColumnFunctionalBound : KPColumnFunctionalBoundStatement := by
  intro F _ _ _ _ m E _ _ _ V _ _ C ρ ℓ ν ψ hρ hℓ hk hs hn
  obtain ⟨g,L,hL,hχ,hJ⟩ := kpColumnFunctionalNonzero F m E V C ρ ℓ ν ψ hρ hℓ
    (kpMirabolicSquareBound F m E V C ρ ℓ hs hn)
  have ht : Tendsto (fun b : E => g * b * g⁻¹) (𝓝 1) (𝓝 1) := by
    have hc : Continuous (fun b : E => g * b * g⁻¹) := by fun_prop
    simpa using hc.tendsto 1
  have hfix : ∀ᶠ b in 𝓝 (1 : E), ∀ v, (ℓ.comp (ρ g)) (ρ b v) = (ℓ.comp (ρ g)) v := by
    filter_upwards [ht.eventually hℓ] with b hb v
    simpa only [LinearMap.comp_apply, ← Module.End.mul_apply, ← map_mul, inv_mul_cancel_right]
      using hb (ρ g v)
  refine ⟨L,hL,hχ,kpColumnFunctionalSmooth F m E V C ρ _ L ν ψ hfix hJ,
    columnFunctional_hasSquareBound C ρ _ L ν ψ hρ hfix hk (hs.translate g) hJ,?_⟩
  intro v hv
  obtain ⟨d,hd⟩ : ∃ d, lastCharacter ψ m d ≠ 1 := by
    by_contra! h
    exact lastCharacter_ne_one ψ m (AddChar.ext _ _ h)
  apply (mul_eq_zero.mp (show (lastCharacter ψ m d - 1) * L v = 0 from ?_)).resolve_left
    (sub_ne_zero.mpr hd)
  rw [← hJ]
  unfold columnIntegral
  simp only [map_sub, LinearMap.comp_apply, ← Module.End.mul_apply, ← map_mul, hv, sub_zero,
    mul_zero, integral_zero]

end Langlands.KazhdanPatterson.MirabolicRank
