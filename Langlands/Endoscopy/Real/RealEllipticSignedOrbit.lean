import Langlands.Endoscopy.Real.RealEllipticOrbitFrame

/-! # Real special orbits in terms of signed columns -/

noncomputable section
set_option autoImplicit false
open scoped Classical

namespace Langlands.Endoscopy.Real.EllipticClifford

open EvenOrthogonal hiding matrix
open EllipticPlanes EllipticFiltration EllipticKilling EllipticTriple EllipticPosition
  EllipticVector EllipticSpin EllipticWord EllipticToral EllipticCone
  EllipticDescent EllipticSplitting EllipticSingular EllipticExponential EllipticCorner EllipticFrame
open private move_columns from Langlands.Endoscopy.Real.RealEllipticOrbitFrame

variable {m : ℕ} {z : PairSigns m} {a b : Spin m}

private theorem swap_realIndex (j : Index m) : (realIndex m j).swap = realIndex m j.swap := by
  unfold realIndex
  split
  · rcases j with (_ | j) | (_ | j) <;> simp [Equiv.swap_apply_def]
  · rfl

/-- The change between two special frames with the same signed columns is real. -/
theorem realSpecial_of_columns (ha : Columns z (vector m a)) (hb : Columns z (vector m b)) :
    RealSpecial (vector m (b * a⁻¹)) := by
  refine ⟨isometry _,special _,?_⟩
  intro i j
  unfold Columns at ha hb
  rw [map_mul, ← pairedTranspose_vector, Matrix.mul_apply, Matrix.mul_apply,
    Fintype.sum_sum_type, Fintype.sum_sum_type, ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib, star_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  simp only [pairedTranspose, Matrix.of_apply, Sum.swap_inl, Sum.swap_inr, swap_realIndex,
    ha, hb, EllipticAlignment.twice_real, star_add, star_mul, star_star, star_intCast]
  ring

variable [NeZero m] {d : ℝˣ} {ρ : ℂ} {e : Chart d z} {E : ComplexChart e}

/-- All functionals with the prescribed toral representative in a special
frame whose columns have signs `z` for the real structure. -/
def signedOrbit (z : PairSigns m) (k : Fin m → ℝ) : Set (Module.Dual ℂ (algebra m)) :=
  {F | ∃ h : Spin m, Represents F h (cartan fun i => (extend (scaled k) i : ℂ)) ∧
    Columns z (vector m h)}

/-- The chart and the choice of compatible square root disappear from the orbit. -/
theorem specialOrbit_differential_eq (hr : ρ ^ 2 = d.val) (hreal : star ρ = if Even m then -ρ else ρ)
    (E : ComplexChart e) (k : Fin m → ℝ) :
    specialOrbit (differential ρ E k) = signedOrbit z k := by
  ext F
  constructor
  · exact move_columns hr hreal
  · rintro ⟨a,ha,hca⟩
    obtain ⟨f,L,he,hdet⟩ := realEllipticFrame m d z e E ρ hr
    obtain ⟨b,hb⟩ := covers m _ (EllipticFrame.isometry hr L) hdet
    have hd := represents realEllipticKilling (realization m) hr hb k
    rw [differential_same ρ he] at hd
    have hcb : Columns z (vector m b) := hb.symm ▸ columns hreal L
    refine ⟨_,realSpecial_of_columns hca hcb,fun T =>
      ⟨(b * a⁻¹) • T,((realization m).mul _ T).symm,?_⟩⟩
    rw [mul_smul,hd,← ha,smul_inv_smul]

end Langlands.Endoscopy.Real.EllipticClifford
