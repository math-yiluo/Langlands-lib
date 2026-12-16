import Langlands.Endoscopy.Real.RealEllipticFourierStatement
import Langlands.Endoscopy.Real.RealEllipticCohomologyProof
import Langlands.Endoscopy.Real.RealEllipticLabelProof
import Langlands.HarmonicAnalysis.ArchimedeanCharacterParameters

/-! # The continuous dual of real twisted elliptic cohomology -/

namespace Langlands.Endoscopy.Real

namespace EllipticCohomology

variable {m : ℕ}

private theorem wave_apply (d : Frequency m) (s : PairSigns m) (t : Fin m → Circle) :
    wave d (s, t) = signLabel m d.1 s * ∏ j, Circle.toUnits (t j) ^ d.2.toAdd j := rfl

/-- Restriction to the sign subgroup reads the sign label. -/
theorem wave_sign (d : Frequency m) (s : PairSigns m) :
    wave d (s, 1) = signLabel m d.1 s := by
  simp only [wave_apply, Pi.one_apply, map_one, one_zpow, Finset.prod_const_one, mul_one]

/-- Restriction to a single fixed circle reads its integral weight. -/
theorem wave_single (d : Frequency m) (i : Fin m) (z : Circle) :
    wave d (1, Pi.mulSingle i z) = Circle.toUnits z ^ d.2.toAdd i := by
  rw [wave_apply, map_one, one_mul, Finset.prod_eq_single i]
  · simp
  · intro j _ hji
    simp [Pi.mulSingle_eq_of_ne hji]
  · simp

private theorem weight_eq {a b : ℤ}
    (h : ∀ z : Circle, Circle.toUnits z ^ a = Circle.toUnits z ^ b) : a = b := by
  by_contra hab
  have hd : ((a - b : ℤ) : ℝ) ≠ 0 := by exact_mod_cast sub_ne_zero.mpr hab
  let t := Real.pi / ((a - b : ℤ) : ℝ)
  have he : Circle.exp t ^ (a - b) = 1 := by
    rw [zpow_sub]
    have e := h (Circle.exp t)
    rw [← map_zpow Circle.toUnits, ← map_zpow Circle.toUnits] at e
    have e' : Circle.exp t ^ a = Circle.exp t ^ b := Circle.ext (congrArg Units.val e)
    rw [e', mul_inv_cancel]
  rw [← Circle.exp_intCast_mul, show ((a - b : ℤ) : ℝ) * t = Real.pi from mul_div_cancel₀ _ hd] at he
  exact Circle.exp_pi_ne_one he

private theorem circle_weight (χ : PairSigns m × (Fin m → Circle) →ₜ* ℂˣ) (i : Fin m) :
    ∃ n : ℤ, ∀ z : Circle, χ (1, Pi.mulSingle i z) = Circle.toUnits z ^ n := by
  let f := χ.toMonoidHom.comp ((MonoidHom.inr (PairSigns m) (Fin m → Circle)).comp
    (MonoidHom.mulSingle (fun _ : Fin m => Circle) i))
  have hc : Continuous f := χ.continuous.comp
    (continuous_const.prodMk (continuous_mulSingle (A := fun _ : Fin m => Circle) i))
  obtain ⟨n, hn⟩ := HarmonicAnalysis.exists_zpow_of_continuous_circle_mul
    (fun z => (f z : ℂ)) (Units.continuous_val.comp hc)
    (by rw [map_one, Units.val_one]) (by intro x y; rw [map_mul, Units.val_mul])
    (fun z => (f z).ne_zero)
  refine ⟨n, fun z => Units.ext ?_⟩
  rw [Units.val_zpow_eq_zpow_val]
  exact hn z

/-- Every continuous character of the coordinate group is a unique product wave. -/
theorem wave_bijective (m : ℕ) : Function.Bijective (wave (m := m)) := by
  constructor
  · intro d e h
    refine Prod.ext ((signLabel_bijective m).1 (MonoidHom.ext fun s => ?_)) ?_
    · rw [← wave_sign d, ← wave_sign e, h]
    · apply Multiplicative.toAdd.injective
      funext i
      apply weight_eq
      intro z
      rw [← wave_single d, ← wave_single e, h]
  intro χ
  obtain ⟨s, hs⟩ := (signLabel_bijective m).2 (χ.toMonoidHom.comp (MonoidHom.inl _ _))
  choose n hn using circle_weight χ
  let d : Frequency m := (s, Multiplicative.ofAdd n)
  have ht : (wave d).toMonoidHom.comp (MonoidHom.inr _ _) =
      χ.toMonoidHom.comp (MonoidHom.inr _ _) := by
    apply MonoidHom.pi_ext
    intro i z
    exact (wave_single d i z).trans (hn i z).symm
  refine ⟨d, ContinuousMonoidHom.ext fun x => ?_⟩
  rw [← Prod.fst_mul_snd x, map_mul, map_mul]
  exact congrArg₂ (· * ·) ((wave_sign d x.1).trans (DFunLike.congr_fun hs x.1))
    (DFunLike.congr_fun ht x.2)

end EllipticCohomology

open EllipticCohomology

/-- Signs and integral weights parametrize the continuous characters of the quotient. -/
theorem realEllipticFourier : RealEllipticFourierStatement := by
  intro m
  have hb : Function.Bijective (fourier realEllipticCohomology m) := by
    constructor
    · intro d e h
      apply (wave_bijective m).1
      ext x : 1
      rw [← fourier_comparison realEllipticCohomology, ← fourier_comparison realEllipticCohomology, h]
    · intro χ
      obtain ⟨d, hd⟩ := (wave_bijective m).2 (χ.comp ⟨comparison m, comparison_continuous m⟩)
      refine ⟨d, ContinuousMonoidHom.ext fun p => ?_⟩
      obtain ⟨x, rfl⟩ := comparison_surjective m p
      rw [fourier_comparison, hd]
      rfl
  refine ⟨MulEquiv.ofBijective _ hb, fourier_comparison realEllipticCohomology, ?_⟩
  intro e he
  apply MulEquiv.ext
  intro d
  ext p : 1
  obtain ⟨x, rfl⟩ := comparison_surjective m p
  exact (he d x).trans (fourier_comparison realEllipticCohomology d x).symm

end Langlands.Endoscopy.Real
