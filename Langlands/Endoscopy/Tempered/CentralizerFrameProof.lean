import Langlands.Endoscopy.Tempered.CentralizerFrameStatement
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps

/-! # A centralizer frame persists near a regular point -/

noncomputable section
open scoped Topology
namespace Langlands.Endoscopy.Tempered
open Filter Module

namespace CentralizerFrame

variable {F : Type*} [NontriviallyNormedField F] [CompleteSpace F]
    {Y : Type*} [NormedAddCommGroup Y] [NormedSpace F Y] [FiniteDimensional F Y]
    {B : Type*} [NormedAddCommGroup B] [NormedSpace F B] [FiniteDimensional F B]
    {R : Type*} [NormedRing R] [NormedAlgebra F R]

private def bracket (i : Y →L[F] R) (w : Y) : Y →L[F] R :=
  ((ContinuousLinearMap.mul F R) (i w) - (ContinuousLinearMap.mul F R).flip (i w)).comp i

omit [CompleteSpace F] [FiniteDimensional F Y] in
private theorem bracket_zero (i : Y →L[F] R) (w z : Y) :
    bracket i w z = 0 ↔ Commute (i z) (i w) := by
  change i w * i z - i z * i w = 0 ↔ i z * i w = i w * i z
  rw [sub_eq_zero, eq_comm]

private theorem nearby (i : Y →L[F] R) (x : Y) (C : Y → B →L[F] Y)
    (hi : Function.Injective (C x)) (hc : ContinuousAt C x)
    (hspan : ∀ z, Commute (i z) (i x) → z ∈ (C x).range)
    (hcomm : ∀ᶠ w in 𝓝 x, ∀ b, Commute (i (C w b)) (i w)) :
    ∀ᶠ w in 𝓝 x, ∀ z, Commute (i z) (i w) ↔ z ∈ (C w).range := by
  obtain ⟨l, hl⟩ := (C x).toLinearMap.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr hi)
  let p := l.toContinuousLinearMap
  have hp : ∀ b, p (C x b) = b := fun b => LinearMap.congr_fun hl b
  let M := fun w => (ContinuousLinearMap.inl F R B).comp (bracket i w) +
    (ContinuousLinearMap.inr F R B).comp p
  have hM (w z : Y) : M w z = (bracket i w z, p z) := by simp [M]
  have hinj : Function.Injective (M x) := by
    apply (LinearMap.ker_eq_bot (f := (M x).toLinearMap)).mp
    apply LinearMap.ker_eq_bot'.mpr
    intro z hz
    change M x z = 0 at hz
    rw [hM] at hz
    obtain ⟨b, rfl⟩ := hspan z ((bracket_zero i x z).mp (congrArg Prod.fst hz))
    have hb : p (C x b) = 0 := congrArg Prod.snd hz
    rw [hp] at hb
    rw [hb, map_zero]
  have hmc : Continuous M := by
    apply Continuous.add _ continuous_const
    apply Continuous.clm_comp continuous_const
    exact ((ContinuousLinearMap.mul F R).continuous.comp i.continuous |>.sub
      ((ContinuousLinearMap.mul F R).flip.continuous.comp i.continuous)).clm_comp continuous_const
  have hpc : ContinuousAt (fun w => p.comp (C w)) x := continuousAt_const.clm_comp hc
  have hmi : ∀ᶠ w in 𝓝 x, Function.Injective (M w) :=
    (hmc.tendsto x).eventually (ContinuousLinearMap.isOpen_injective.eventually_mem hinj)
  have hpi : ∀ᶠ w in 𝓝 x, Function.Injective (p.comp (C w)) :=
    hpc.tendsto.eventually (ContinuousLinearMap.isOpen_injective.eventually_mem
      (show Function.Injective (p.comp (C x)) from fun a b h =>
        (hp a).symm.trans (h.trans (hp b))))
  filter_upwards [hcomm, hmi, hpi] with w hw hm h' z
  constructor
  · intro hz
    obtain ⟨b, hb⟩ := (LinearMap.injective_iff_surjective
      (f := (p.comp (C w)).toLinearMap)).mp h' (p z)
    refine ⟨b, hm ?_⟩
    change M w (C w b) = M w z
    rw [hM, hM, (bracket_zero _ _ _).mpr hz, (bracket_zero _ _ _).mpr (hw b)]
    exact Prod.ext rfl hb
  · rintro ⟨b, rfl⟩
    exact hw b

end CentralizerFrame
open CentralizerFrame

theorem centralizerFrame : CentralizerFrameStatement := by
  intro F _ _ Y _ _ _ B _ _ _ R _ _ _ i t x C q hi hcyc hnd hbr hC hc hspan hcomm hq
  refine ⟨?_, nearby i x C hC hc hspan hcomm⟩
  have hx := hcomm.self_of_nhds
  obtain ⟨l, hl⟩ := i.toLinearMap.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hi)
  let d := l.toContinuousLinearMap.comp (bracket i x)
  have hd (z : Y) : i (d z) = i x * i z - i z * i x := by
    change i (l (i x * i z - i z * i x)) = _
    obtain ⟨y, hy⟩ := hbr z
    change i y = _ at hy
    rw [← hy, show l (i y) = y from LinearMap.congr_fun hl y]
  have hker : d.ker = (C x).range := by
    ext z
    change d z = 0 ↔ _
    rw [← hi.eq_iff, hd, map_zero, sub_eq_zero, eq_comm]
    exact ⟨hspan z, by rintro ⟨b, rfl⟩; exact hx b⟩
  let β : LinearMap.BilinForm F Y := LinearMap.mk₂ F (fun u v => t (i u * i v))
    (by intros; simp [add_mul]) (by intros; simp)
    (by intros; simp [mul_add]) (by intros; simp)
  have hβ : LinearMap.ker β = ⊥ := LinearMap.ker_eq_bot'.mpr fun y hy =>
    hnd y (fun z => LinearMap.congr_fun hy z)
  have horth : q.ker = β.orthogonal (C x).range := by
    ext z
    change q z = 0 ↔ _
    rw [hq, LinearMap.BilinForm.mem_orthogonal_iff]
    exact ⟨by rintro h _ ⟨b, rfl⟩; exact h b, fun h b => h _ ⟨b, rfl⟩⟩
  have hle : d.range ≤ q.ker := by
    rintro _ ⟨z, rfl⟩
    apply (hq _).mpr
    intro b
    change t (i (C x b) * i (d z)) = 0
    rw [hd, mul_sub, map_sub, sub_eq_zero, ← mul_assoc, (hx b).eq, mul_assoc, hcyc (i x),
      mul_assoc]
  have hdim := LinearMap.BilinForm.finrank_add_finrank_orthogonal' (B := β) (C x).range
  rw [← horth, hβ, inf_bot_eq, finrank_bot, add_zero] at hdim
  have hdq := q.toLinearMap.finrank_range_add_finrank_ker
  have hdd := d.toLinearMap.finrank_range_add_finrank_ker
  change finrank F d.range + finrank F d.ker = finrank F Y at hdd
  change finrank F q.range + finrank F q.ker = finrank F Y at hdq
  rw [hker] at hdd
  have hdimC : finrank F (C x).range = finrank F B :=
    LinearMap.finrank_range_of_inj (f := (C x).toLinearMap) hC
  exact ⟨d, hd, Submodule.eq_top_of_finrank_eq (by omega),
    (Submodule.eq_of_le_of_finrank_le hle (by omega)).symm⟩

end Langlands.Endoscopy.Tempered
