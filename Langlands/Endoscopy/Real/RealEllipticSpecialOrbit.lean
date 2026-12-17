import Langlands.Endoscopy.Real.RealEllipticRealCone

/-! # Coadjoint limits under the full group of real special isometries -/

noncomputable section

namespace Langlands.Endoscopy.Real.EllipticClifford

open EvenOrthogonal hiding matrix
open EllipticKilling EllipticTriple EllipticCone EllipticExponential EllipticKernel EllipticToral
  EllipticFiltration EllipticSpin
open Filter Topology

variable {m : ℕ}

/-- Special isometries of the split pairing fixed by the real form. -/
def RealSpecial (M : Mat m) : Prop :=
  EllipticFiltration.Isometry M ∧ M.det = 1 ∧
    ∀ i j, star (M (realIndex m i) (realIndex m j)) = M i j

/-- The coadjoint orbit, with precomposition by conjugation in the vector model. -/
def specialOrbit (D : Module.Dual ℂ (algebra m)) : Set (Module.Dual ℂ (algebra m)) :=
  {F | ∃ M : Mat m, RealSpecial M ∧ ∀ T, ∃ Y, matrix Y * M = M * matrix T ∧ F T = D Y}

/-- Positive rescalings tending to zero, with convergence on the real form. -/
def asymptoticCone (W : Set (Module.Dual ℂ (algebra m))) : Set (Module.Dual ℂ (algebra m)) :=
  {X | ∃ (c : ℕ → ℝ) (f : ℕ → Module.Dual ℂ (algebra m)), (∀ n, 0 < c n) ∧
    Tendsto c atTop (𝓝 0) ∧ (∀ n, f n ∈ W) ∧
    ∀ T, Rational T → Tendsto (fun n => (c n : ℂ) * f n T) atTop (𝓝 (X T))}

variable {D F : Module.Dual ℂ (algebra m)}

theorem lift_specialOrbit (h : F ∈ specialOrbit D) :
    ∃ g : Spin m, RealSpecial (vector m g) ∧ ∀ T, F T = D (g • T) := by
  obtain ⟨M,hM,hf⟩ := h
  obtain ⟨g,rfl⟩ := covers m M hM.1 hM.2.1
  refine ⟨g,hM,fun T => ?_⟩
  obtain ⟨Y,hY,he⟩ := hf T
  rw [he]
  apply congrArg D
  apply matrix_injective
  rw [(realization m).equivariant, ← hY, mul_assoc, ← map_mul, mul_inv_cancel, map_one, mul_one]

theorem RealSpecial.fixed {g : Spin m} (h : RealSpecial (vector m g)) :
    vector m ((realSymmetry m).onSpin g) = vector m g := by
  ext i j
  rw [(actions m).real, h.2.2]

variable [NeZero m]

private theorem fixed_ratio {a b : Spin m} (ha : RealSpecial (vector m a))
    (hb : RealSpecial (vector m b)) (h : (realSymmetry m).onSpin a = a ↔
      (realSymmetry m).onSpin b = b) : (realSymmetry m).onSpin (a⁻¹ * b) = a⁻¹ * b := by
  rw [map_mul, map_inv]
  by_cases e : (realSymmetry m).onSpin a = a
  · rw [e,h.mp e]
  obtain ⟨u,hu,pu⟩ := kernel_difference (vectorTorus m) ha.fixed
  obtain ⟨v,hv,pv⟩ := kernel_difference (vectorTorus m) hb.fixed
  have eu : u ≠ 1 := by rintro rfl; simp [map_one] at hu; exact e hu
  have ev : v ≠ 1 := by rintro rfl; simp [map_one] at hv; exact e (h.mpr hv)
  rw [hu,hv,only_one pu pv eu ev,(central (vectorTorus m) v pv a).eq,
    (central (vectorTorus m) v pv b).eq,mul_inv_rev,mul_assoc,inv_mul_cancel_left]

/-- After a fixed real special translate the remaining conjugations lift to real spin. -/
theorem translate_inCone (h : whittakerCovector m ∈ asymptoticCone (specialOrbit D)) :
    ∃ F ∈ specialOrbit D, InCone (realSymmetry m).onSpin F := by
  obtain ⟨c,f,hc,ht,hf,hl⟩ := h
  choose g hg he using fun n => lift_specialOrbit (hf n)
  let P := fun n => (realSymmetry m).onSpin (g n) = g n
  obtain ⟨φ,hφ,hp⟩ : ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ n, (P (φ 0) ↔ P (φ n)) := by
    by_cases h : ∃ᶠ n in atTop, P n
    · obtain ⟨φ,hφ,hp⟩ := extraction_of_frequently_atTop h
      exact ⟨φ,hφ,fun n => iff_of_true (hp 0) (hp n)⟩
    · obtain ⟨φ,hφ,hp⟩ := extraction_of_eventually_atTop (not_frequently.mp h)
      exact ⟨φ,hφ,fun n => iff_of_false (hp 0) (hp n)⟩
  refine ⟨f (φ 0),hf _,c ∘ φ,fun n => (g (φ 0))⁻¹ * g (φ n),fun n => hc _,
    ht.comp hφ.tendsto_atTop,fun n => fixed_ratio (hg _) (hg _) (hp n),fun T => ?_⟩
  have lim := tendsto_of_rational (f := fun n => (c n : ℂ) • f n) (D := whittakerCovector m) hl T
  simp only [he (φ 0), ← mul_smul, mul_inv_cancel_left, Function.comp_apply]
  simp only [LinearMap.smul_apply, smul_eq_mul, he] at lim
  exact lim.comp hφ.tendsto_atTop

end Langlands.Endoscopy.Real.EllipticClifford
