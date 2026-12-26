import Langlands.Endoscopy.Tempered.TracePowerFrameStatement
import Langlands.Endoscopy.Tempered.CentralizerFrameProof

/-! # Differentiating the weighted trace powers -/

noncomputable section
open scoped Topology RightActions
namespace Langlands.Endoscopy.Tempered
open Filter

namespace TracePowerFrame

variable {F : Type*} [NontriviallyNormedField F] [CompleteSpace F]
    {Y : Type*} [NormedAddCommGroup Y] [NormedSpace F Y]
    {R : Type*} [NormedRing R] [NormedAlgebra F R] [FiniteDimensional F R]

private theorem component (i : Y →L[F] R) (t : R →ₗ[F] F) (u : R) (k : ℕ) (x : Y)
    (hcyc : ∀ a b, t (a * b) = t (b * a)) (hu : Commute u (i x)) :
    ∃ q : Y →L[F] F, HasStrictFDerivAt (fun w => t (u * i w ^ (k + 1))) q x ∧
      ∀ z, q z = ((k + 1 : ℕ) : F) * t (u * i x ^ k * i z) := by
  let T := t.toContinuousLinearMap.comp ((ContinuousLinearMap.mul F R) u)
  have h := T.hasStrictFDerivAt.comp x (i.hasStrictFDerivAt.pow' (k + 1))
  refine ⟨_, h, fun z => ?_⟩
  rw [ContinuousLinearMap.comp_apply, sum_apply, map_sum]
  have he (a : ℕ) (ha : a ∈ Finset.range (k + 1)) :
      T ((i x ^ ((k + 1).pred - a) •> i <• i x ^ a) z) = t (u * i x ^ k * i z) := by
    have hle : a ≤ k := Nat.le_of_lt_succ (Finset.mem_range.mp ha)
    change t (u * (i x ^ (k - a) * i z * i x ^ a)) = _
    rw [← mul_assoc, hcyc _ (i x ^ a), ← mul_assoc, ← mul_assoc,
      (hu.pow_right a).symm.eq, mul_assoc u, ← pow_add, Nat.add_sub_of_le hle]
  rw [Finset.sum_congr rfl he, Finset.sum_const, Finset.card_range, nsmul_eq_mul]

private theorem coordinates {J : Type*} [Fintype J] (i : Y →L[F] R) (hi : Function.Injective i)
    (v : Y → J → R) (hv : ∀ w j, v w j ∈ i.range) (hc : ∀ j, Continuous fun w => v w j) :
    ∃ C : Y → (J → F) →L[F] Y, Continuous C ∧ ∀ w b, i (C w b) = ∑ j, b j • v w j := by
  obtain ⟨l, hl⟩ := i.toLinearMap.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hi)
  let p := fun j : J => ContinuousLinearMap.proj (R := F) (φ := fun _ : J => F) j
  let A := fun j : J => ContinuousLinearMap.smulRightL F (J → F) Y (p j)
  let C := fun w => ∑ j : J, A j (l.toContinuousLinearMap (v w j))
  refine ⟨C, continuous_finsetSum _ (fun j _ => (A j).continuous.comp
    (l.toContinuousLinearMap.continuous.comp (hc j))), ?_⟩
  intro w b
  unfold C
  rw [sum_apply, map_sum]
  apply Finset.sum_congr rfl
  intro j _
  change i (b j • l (v w j)) = _
  obtain ⟨z, hz⟩ := hv w j
  change i z = _ at hz
  rw [← hz, show l (i z) = z from LinearMap.congr_fun hl z, map_smul]

end TracePowerFrame
open TracePowerFrame

theorem tracePowerFrame : TracePowerFrameStatement := by
  intro F _ _ _ Y _ _ _ R _ _ _ J _ i t u k v χ hi hcyc hnd hu hv
  classical
  obtain ⟨C, hc, hC⟩ := coordinates i hi v hv (by intro j; unfold v; fun_prop)
  refine ⟨C, hc, hC, ?_⟩
  intro x hbr hind hspan
  have hinj : Function.Injective (C x) := by
    apply (LinearMap.ker_eq_bot (f := (C x).toLinearMap)).mp
    apply LinearMap.ker_eq_bot'.mpr
    intro b hb
    change C x b = 0 at hb
    have he := hC x b
    rw [hb, map_zero] at he
    exact funext (Fintype.linearIndependent_iff.mp hind b he.symm)
  have hs (z) (hz : Commute (i z) (i x)) : z ∈ (C x).range := by
    obtain ⟨b, hb⟩ := (Submodule.mem_span_range_iff_exists_fun F).mp (hspan z hz)
    exact ⟨b, hi ((hC x b).trans hb)⟩
  have hcomm (w : Y) (b : J → F) : Commute (i (C w b)) (i w) := by
    rw [hC]
    exact Commute.sum_left _ _ _ fun j _ =>
      ((hu w j).mul_left ((Commute.refl (i w)).pow_left (k j))).smul_left _
  choose q hq hval using fun j => component i t (u j) (k j) x hcyc (hu x j)
  let Q := ContinuousLinearMap.pi q
  have hder : HasStrictFDerivAt χ Q x := hasStrictFDerivAt_pi.mpr hq
  have hker (z : Y) : Q z = 0 ↔ ∀ b, t (i (C x b) * i z) = 0 := by
    constructor
    · intro hz b
      rw [hC, Finset.sum_mul, map_sum]
      apply Finset.sum_eq_zero
      intro j _
      have h : q j z = 0 := congrFun hz j
      rw [hval] at h
      have he : t (v x j * i z) = 0 := (mul_eq_zero.mp h).resolve_left
        (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _))
      rw [smul_mul_assoc, map_smul, he, smul_zero]
    · intro hb
      funext j
      change q j z = 0
      have h := hb (Pi.single j 1)
      rw [hC] at h
      have hz : t (v x j * i z) = 0 := by simpa [Pi.single_apply] using h
      rw [hval, show t (u j * i x ^ k j * i z) = 0 from hz, mul_zero]
  obtain ⟨⟨d, hd, hsur, heq⟩, hnear⟩ := centralizerFrame i t x C Q hi hcyc hnd hbr hinj
    hc.continuousAt hs (.of_forall hcomm) hker
  exact ⟨hinj, hnear, d, Q, hd, hder, fun z j => hval j z, hsur, heq⟩

end Langlands.Endoscopy.Tempered
