import Langlands.Endoscopy.SimultaneousTransfer.ParabolicJacobian
import Langlands.Endoscopy.Weighted.UnipotentBijectionProof

/-! # Haar measure in filtered coordinates on a group -/

noncomputable section
namespace Langlands.Endoscopy.SimultaneousTransfer
open MeasureTheory
open scoped NNReal ENNReal

namespace ParabolicChart

universe u v z

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F]
    {V : Type v} [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    [TopologicalSpace V] [IsModuleTopology F V]
    [LocallyCompactSpace V] [SecondCountableTopology V]
    {H : Type z} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    [MeasurableSpace H] [BorelSpace H]
    (ν : Measure H) [ν.IsHaarMeasure]
    (W : ℕ → Submodule F V) (r : ℕ) (h₀ : W 0 = ⊤) (hr : W r = ⊥) (hW : Antitone W)
    (E : V ≃ₜ H)
    (hmul : ∀ i a b s t, s ∈ W i → t ∈ W i →
      E.symm (E (a + s) * E (b + t)) - E.symm (E a * E b) - (s + t) ∈ W (i + 1))
include h₀ hr hW hmul

/-- Haar scaling for a map triangular in coordinates for which the group product
has ordinary addition as its linear part on each successive quotient. -/
theorem map_of_filtered (A : V →ₗ[F] V) (hA : ∀ i, ∀ w ∈ W i, A w ∈ W i)
    (hi : Function.Injective A) (f : H → H) (hf : Continuous f)
    (htri : ∀ i x, ∀ w ∈ W i,
      E.symm (f (E (x + w))) - E.symm (f (E x)) - A w ∈ W (i + 1)) :
    let a := (LocalField.residueNormalizedAbsoluteValue F A.det).toNNReal
    0 < a ∧ ν.map f = (a : ℝ≥0∞)⁻¹ • ν := by
  let : MeasurableSpace V := borel V
  have : BorelSpace V := ⟨rfl⟩
  have : IsTopologicalAddGroup V := IsModuleTopology.isTopologicalAddGroup F V
  have : LocallyCompactSpace H := E.symm.isOpenEmbedding.locallyCompactSpace
  have : SecondCountableTopology H := E.symm.isInducing.secondCountableTopology
  let μ : Measure V := Measure.addHaar
  have hbij := Weighted.unipotentBijection μ W r h₀ hr hW
  have hleft : (μ.map E).IsMulLeftInvariant := by
    refine ⟨fun g => ?_⟩
    obtain ⟨v, rfl⟩ := E.surjective g
    let T := fun x => E.symm (E v * E x)
    have hT : Measurable T :=
      (E.symm.continuous.comp ((continuous_const_mul _).comp E.continuous)).measurable
    have ht := (hbij LinearMap.id (fun _ _ h => h) (fun _ _ h => h) T hT
      (fun i x w hw => by
        simpa only [add_zero, zero_add, LinearMap.id_apply, T] using
          hmul i v x 0 w (W i).zero_mem hw)).2
    rw [LinearMap.det_id, map_one, inv_one, ENNReal.ofReal_one, one_smul] at ht
    have he : (E v * ·) ∘ E = E ∘ T := funext fun x => (E.apply_symm_apply _).symm
    rw [Measure.map_map (measurable_const_mul _) E.continuous.measurable, he,
      ← Measure.map_map E.continuous.measurable hT, ht]
  have : IsFiniteMeasureOnCompacts (μ.map E) := Measure.IsFiniteMeasureOnCompacts.map μ E
  have : (μ.map E).IsOpenPosMeasure := E.continuous.isOpenPosMeasure_map E.surjective
  have : (μ.map E).IsHaarMeasure := { hleft with }
  have hpos : 0 < LocalField.residueNormalizedAbsoluteValue F A.det := by
    apply AbsoluteValue.pos
    exact fun h => (LinearMap.det_eq_zero_iff_ker_ne_bot.mp h) (LinearMap.ker_eq_bot.mpr hi)
  refine ⟨Real.toNNReal_pos.mpr hpos, change_haar (μ.map E) ν hf.measurable ?_⟩
  let T := fun x => E.symm (f (E x))
  have hT : Measurable T := (E.symm.continuous.comp (hf.comp E.continuous)).measurable
  have ht := (hbij A hA hi T hT htri).2
  have he : f ∘ E = E ∘ T := funext fun x => (E.apply_symm_apply _).symm
  rw [Measure.map_map hf.measurable E.continuous.measurable, he,
    ← Measure.map_map E.continuous.measurable hT, ht, Measure.map_smul _ E.continuous.measurable.aemeasurable,
    ENNReal.ofReal_inv_of_pos hpos]
  rfl

/-- An automorphism acting linearly in the coordinates scales Haar by its
inverse absolute determinant. If it fixes no nonzero vector, the twisted
commutator also scales Haar by the determinant rule. -/
theorem map_action_and_commutator (hneg : ∀ x, E (-x) = (E x)⁻¹)
    (φ : H ≃ₜ* H) (A B : V →ₗ[F] V)
    (ha : ∀ x, φ (E x) = E (A x)) (hb : ∀ x, φ.symm (E x) = E (B x))
    (hs : ∀ i, A '' (W i : Set V) = W i) :
    let a := (LocalField.residueNormalizedAbsoluteValue F A.det).toNNReal
    let b := (LocalField.residueNormalizedAbsoluteValue F (LinearMap.det (LinearMap.id - B))).toNNReal
    ν.map φ = (a : ℝ≥0∞)⁻¹ • ν ∧
      ((∀ x, A x = x → x = 0) → 0 < b ∧
        ν.map (fun x => φ.symm x⁻¹ * x) = (b : ℝ≥0∞)⁻¹ • ν) := by
  have hAB (x : V) : A (B x) = x := by
    apply E.injective
    rw [← ha, ← hb, ContinuousMulEquiv.apply_symm_apply]
  have hA : Function.Injective A := by
    intro x y h
    apply E.injective
    apply φ.injective
    rw [ha, ha, h]
  have hB (i : ℕ) (w : V) (hw : w ∈ W i) : B w ∈ W i := by
    obtain ⟨v, hv, hvw⟩ := (show w ∈ A '' (W i : Set V) by rw [hs]; exact hw)
    rwa [hA ((hAB w).trans hvw.symm)]
  have hmap := map_of_filtered ν W r h₀ hr hW E hmul
  constructor
  · have hA' (i : ℕ) (w : V) (hw : w ∈ W i) : A w ∈ W i := by
      show A w ∈ (W i : Set V)
      rw [← hs]
      exact ⟨w, hw, rfl⟩
    refine (hmap A hA' hA φ φ.continuous ?_).2
    intro i x w hw
    simp [ha]
  · intro hfix
    let D : V →ₗ[F] V := LinearMap.id - B
    have hi : Function.Injective D := by
      apply (injective_iff_map_eq_zero _).mpr
      intro x hx
      have he : x = B x := sub_eq_zero.mp hx
      exact hfix x ((congrArg A he).trans (hAB x))
    refine hmap D (fun i w hw => (W i).sub_mem hw (hB i w hw)) hi
      (fun x => φ.symm x⁻¹ * x) (by fun_prop) ?_
    intro i x w hw
    have h := hmul i (-B x) x (-B w) w ((W i).neg_mem (hB i w hw)) hw
    have hd : D w = -B w + w := by simp [D, sub_eq_neg_add]
    simp only [← hneg, hb, map_neg, map_add, neg_add, hd]
    exact h

end ParabolicChart
end Langlands.Endoscopy.SimultaneousTransfer
