import Langlands.Representation.Unramified.SpectralSystem
import Langlands.Global.Adelic
import Langlands.Global.AdelicFunctoriality.FiniteComparisonReduction
import Langlands.Global.AdelicFunctoriality.FinitePlaceEquivUnder

/-! # Spectral and ramification comparisons at places in degree one -/

open scoped BigOperators NumberField

namespace Langlands.Automorphic.Unramified.CyclicStableDescentReduction

open Langlands.Global Langlands.Global.AdelicFunctoriality Langlands.Unramified

/-- The spectrum at equal places, read through two definedness proofs. -/
theorem eigenvalues_congr_place {I : Type*} {n : ℕ} (s : SpectralSystem I n) {u u' : I}
    (h : u = u') (hu : u ∉ s.exceptional) (hu' : u' ∉ s.exceptional) :
    s.eigenvalues u hu = s.eigenvalues u' hu' := by
  subst h
  rfl

universe uF uE

variable {F : Type uF} {E : Type uE} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]

/-- In an extension of degree one, every ramification index is one. -/
theorem ramificationIdx_eq_one_of_finrank_eq_one (h : Module.finrank F E = 1)
    (v : FinitePlace F) (w : FinitePlacesAbove E v) :
    w.1.asIdeal.ramificationIdx (𝓞 F) = 1 := by
  classical
  have hw : w.1.asIdeal.LiesOver v.asIdeal := w.2
  have hsum := finitePlacesAbove_sum_ramification_inertia (L := E) v
  rw [h] at hsum
  have hle := Finset.single_le_sum (f := fun q : FinitePlacesAbove E v =>
      q.1.asIdeal.ramificationIdx (𝓞 F) * q.1.asIdeal.inertiaDeg (𝓞 F))
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ w)
  rw [hsum] at hle
  have he : 0 < w.1.asIdeal.ramificationIdx (𝓞 F) :=
    Ideal.ramificationIdx_pos (R := 𝓞 F) w.1.asIdeal
  have hf : w.1.asIdeal.inertiaDeg (𝓞 F) = 1 := inertiaDeg_eq_one_of_finrank_eq_one h w.1
  have hle' : w.1.asIdeal.ramificationIdx (𝓞 F) * w.1.asIdeal.inertiaDeg (𝓞 F) ≤ 1 := hle
  rw [hf, mul_one] at hle'
  omega

end Langlands.Automorphic.Unramified.CyclicStableDescentReduction
