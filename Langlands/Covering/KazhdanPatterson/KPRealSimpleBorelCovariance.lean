import Langlands.Covering.KazhdanPatterson.KPUnipotentLiftConjugation
import Langlands.Representation.NormalizedIntertwining.Archimedean.PositiveIntertwiningConvergence
import Langlands.Representation.Whittaker.CompatibleTorus
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-! # Borel covariance of the real simple-reflection integral on a cover -/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open MeasureTheory Langlands.GeneralLinear Langlands.Whittaker
open Langlands.GeneralLinear.PositiveSpherical
open Langlands.NormalizedIntertwining.Archimedean.PositiveIntertwining

namespace Langlands.KazhdanPatterson

universe v w

variable {m : ℕ} {i j : Fin (m + 1)}

/-- The adjacent real upper transvection as an element of the unitriangular subgroup. -/
def kpRealSimpleRoot (hij : i.val + 1 = j.val) (t : ℝ) : upperUnipotent (m + 1) ℝ :=
  ⟨PositiveSpherical.transvectionUnit i j (ne_of_succ hij) t,
    transvectionUnit_mem_upperUnipotent (lt_of_succ hij) t⟩

variable {W : Type v} [Group W] {E : Type w} [Group E]
  {q : W →* GeneralLinear (m + 1) ℝ} {n : ℕ}
  (hn : (n : ℝ) ≠ 0) (hq : Function.Surjective q) (hc : q.ker ≤ Subgroup.center W)
  (hk : ∀ z ∈ q.ker, z ^ n = 1) (hij : i.val + 1 = j.val)
  (ι : W →* E)

/-- The real simple-reflection integral transforms under a lifted diagonal and upper
unipotent by the torus multiplier and the Jacobian of the root coordinate. -/
def KPRealSimpleBorelCovarianceStatement : Prop :=
  let l := (glUpperUnipotentSplitting n hn q hq hc hk).default.val
  ∀ (d a : Fin (m + 1) → ℝˣ) (w b : W),
    q w = permutation (m + 1) ℝ (Equiv.swap i j) * Iwasawa.diagonalUnits d →
    q b = Iwasawa.diagonalUnits a →
    ∀ (f : E → ℂ), (∀ u g, f (ι (l u) * g) = f g) →
    ∀ B : ℂ, (∀ g, f (ι (w * b * w⁻¹) * g) = B * f g) →
      ∀ (u : upperUnipotent (m + 1) ℝ) (g : E),
        (∫ t : ℝ, f (ι (w * l (kpRealSimpleRoot hij t)) * (ι (b * l u) * g))) =
          B * ((|(a i : ℝ)⁻¹ * (a j : ℝ)|⁻¹ : ℝ) : ℂ) *
            ∫ t : ℝ, f (ι (w * l (kpRealSimpleRoot hij t)) * g)

theorem kpRealSimpleBorelCovariance : KPRealSimpleBorelCovarianceStatement hn hq hc hk hij ι := by
  intro d a w b hw hb f hU B hB u g
  let l := (glUpperUnipotentSplitting n hn q hq hc hk).default.val
  let α := (a i : ℝ)⁻¹ * (a j : ℝ)
  let x := kpRealSimpleRoot hij
  let s := Equiv.swap i j
  have hscale (t : ℝ) : b⁻¹ * l (x t) * b = l (x (α * t)) := by
    have hmat : q b⁻¹ * (x t).val * (q b⁻¹)⁻¹ = (x (α * t)).val := by
      rw [map_inv, inv_inv, hb]
      change (Iwasawa.diagonalUnits a)⁻¹ *
          PositiveSpherical.transvectionUnit i j (ne_of_succ hij) t * Iwasawa.diagonalUnits a =
        PositiveSpherical.transvectionUnit i j (ne_of_succ hij) (α * t)
      rw [mul_assoc, transvectionUnit_mul_diagonalUnits, inv_mul_cancel_left]
    have hmem : q b⁻¹ * (x t).val * (q b⁻¹)⁻¹ ∈ upperUnipotent (m + 1) ℝ := by
      rw [hmat]
      exact (x (α * t)).property
    have h := conj_glUpperUnipotentSplitting hn hq hc hk b⁻¹ (x t) hmem
    change b⁻¹ * l (x t) * b⁻¹⁻¹ = l ⟨_, hmem⟩ at h
    rw [inv_inv, show (⟨_, hmem⟩ : upperUnipotent (m + 1) ℝ) = x (α * t) from
      Subtype.ext hmat] at h
    exact h
  let G (t : ℝ) := f (ι (w * l (x t)) * g)
  have hpt (t : ℝ) :
      f (ι (w * l (x t)) * (ι (b * l u) * g)) = B * G (u.val i j + α * t) := by
    let c := u.val i j + α * t
    let z := x (α * t) * u * (x c)⁻¹
    have hz : z.val i j = 0 := transvection_conj_entry hij u.property (α * t)
    have hperm :
        permutation (m + 1) ℝ s * z.val * (permutation (m + 1) ℝ s)⁻¹ ∈
          upperUnipotent (m + 1) ℝ := by
      have hs : (permutation (m + 1) ℝ s)⁻¹ = permutation (m + 1) ℝ s := by simp [s]
      simpa only [simpleReflection, hs, s] using
        (permutation_inv_conj_mem_upperUnipotent_of_entry hij z.property hz)
    have hconj : q w * z.val * (q w)⁻¹ ∈ upperUnipotent (m + 1) ℝ := by
      rw [hw]
      exact monomial_conj_mem_upperUnipotent s d hperm
    have hl := conj_glUpperUnipotentSplitting hn hq hc hk w z hconj
    change w * l z * w⁻¹ = l ⟨_, hconj⟩ at hl
    have hmove : l (x t) * b = b * l (x (α * t)) := by
      rw [← hscale t]
      group
    have hsplit : w * l (x t) * (b * l u) =
        w * b * w⁻¹ * (w * l z * w⁻¹) * (w * l (x c)) := by
      rw [mul_assoc w, ← mul_assoc (l (x t)), hmove]
      simp only [z, map_mul, map_inv]
      group
    rw [← mul_assoc, ← map_mul, hsplit, map_mul, map_mul, mul_assoc, mul_assoc,
      hB, hl, hU]
  calc
    _ = ∫ t : ℝ, B * G (u.val i j + α * t) :=
      integral_congr_ae (Filter.Eventually.of_forall hpt)
    _ = B * ∫ t : ℝ, G (u.val i j + α * t) := integral_const_mul B _
    _ = _ := by
      rw [Measure.integral_comp_mul_left (fun t => G (u.val i j + t)) α,
        integral_add_left_eq_self, Complex.real_smul, abs_inv]
      exact (mul_assoc _ _ _).symm

end Langlands.KazhdanPatterson
