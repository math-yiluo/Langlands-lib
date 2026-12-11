import Langlands.Covering.KazhdanPatterson.KPAdelicRealAngleChart
import Langlands.Covering.KazhdanPatterson.KPRealSimpleNormalization
import Langlands.Representation.NormalizedIntertwining.Archimedean.AdjacentLanding

/-! # The opposite real rank-one chart on the adelic cover -/

noncomputable section

set_option autoImplicit false

namespace Langlands.KazhdanPatterson

open Set MeasureTheory Langlands.Archimedean Langlands.GeneralLinear Langlands.Global
open Langlands.NormalizedIntertwining.Archimedean RealSwapLandingRankOne
open Langlands.NormalizedIntertwining.Archimedean.RealRankOneFourier
open RealBlockRotation
open scoped Real

universe u w

variable {K : Type u} [Field K] [NumberField K] {r : ℕ} {E : Type w} [Group E]
  [TopologicalSpace E] [IsTopologicalGroup E] {p : E →* AdelicGL K r}

private theorem blockRotation_pi_eq_diagonal {i j : Fin r} (hij : j.val = i.val + 1) :
    blockRotation r i π = Iwasawa.diagonalUnits (adjacentDiagonal ℝ i j (-1) (-1)) := by
  have hp : (i : ℕ) + 1 < r := hij ▸ j.isLt
  have hi : RealBlockRotation.ia hp = i := Fin.ext rfl
  have hj : RealBlockRotation.ib hp = j := Fin.ext hij.symm
  have hne : i ≠ j := by omega
  rw [blockRotation_pi hp, hi, hj]
  apply Units.ext
  rw [Units.val_mul, Unitary.val_toUnits_apply, Unitary.val_toUnits_apply,
    signReflection_val, signReflection_val, Matrix.diagonal_mul_diagonal,
    Iwasawa.diagonalUnits_val]
  congr 1
  funext a
  by_cases hai : a = i <;> by_cases haj : a = j <;>
    simp [adjacentDiagonal, hai, haj, hne, hne.symm]

private theorem commute_realLift (hp : IsCoveringMap p) (e : E)
    {b : ℝ → E} (hb : Continuous b) (hb₀ : b 0 = 1)
    (hproj : ∀ t, Commute (p e) (p (b t))) (t : ℝ) :
    Commute e (b t) := by
  have h := hp.eq_of_comp_eq (g₁ := fun s => e * b s) (g₂ := fun s => b s * e)
    (continuous_const.mul hb) (hb.mul continuous_const)
    (funext fun s => by simpa only [Function.comp_apply, map_mul] using (hproj s).eq)
    0 (by rw [hb₀, mul_one, one_mul])
  exact congrFun h t

/-- In the lifted adelic real chart, replacing the representative by the opposite
quarter-turn shifts the rotation factor by `-π`, with the same upper root and
positive coroot factors. -/
def KPRealOppositeAngleChartStatement
    {K : Type u} [Field K] [NumberField K] {r : ℕ} {E : Type w} [Group E] [TopologicalSpace E]
    [IsTopologicalGroup E] {p : E →* AdelicGL K r} (P : ArchimedeanPlaceModel K ℝ) (i j : Fin r) : Prop :=
  IsCoveringMap p → ∀ (hij : j.val = i.val + 1) (k x a : ℝ → E),
    k 0 = 1 → (∀ s t, k (s + t) = k s * k t) →
    p (k π) = P.inclusion r (blockRotation r i π) →
    Continuous x → x 0 = 1 →
    (∀ t, p (x t) = P.inclusion r (Matrix.GeneralLinearGroup.transvection i j (by omega) t)) →
    Continuous a → a 0 = 1 →
    (∀ t, p (a t) = P.inclusion r (realAnglePositiveCoroot i j t)) →
    (∀ θ ∈ Ioo 0 π, k (π / 2) * x (cotan θ) =
      x (-Real.cos θ * Real.sin θ) * (a (Real.log (Real.sin θ)) * k θ)) →
    ∀ θ ∈ Ioo 0 π, k (-(π / 2)) * x (cotan θ) =
      x (-Real.cos θ * Real.sin θ) * (a (Real.log (Real.sin θ)) * k (θ - π))

set_option maxHeartbeats 600000 in
theorem kpRealOppositeAngleChart (P : ArchimedeanPlaceModel K ℝ) (i j : Fin r) :
    KPRealOppositeAngleChartStatement (p := p) P i j := by
  intro hp hij k x a hk₀ hkadd hkproj hx hx₀ hxproj ha ha₀ haproj hchart θ hθ
  have hne : i ≠ j := by omega
  have hkneg : k (-π) = (k π)⁻¹ := by
    rw [eq_inv_iff_mul_eq_one, ← hkadd, neg_add_cancel, hk₀]
  have hc : p (k π) = P.inclusion r (Iwasawa.diagonalUnits (adjacentDiagonal ℝ i j (-1) (-1))) :=
    hkproj.trans (congrArg (P.inclusion r) (blockRotation_pi_eq_diagonal hij))
  have hxc (t : ℝ) : Commute (k (-π)) (x t) := by
    rw [hkneg, Commute.inv_left_iff]
    apply commute_realLift hp (k π) hx hx₀ _ t
    intro s
    rw [hc, hxproj]
    apply Commute.map _ (P.inclusion r)
    apply Commute.symm
    change Matrix.GeneralLinearGroup.transvection i j hne s *
        Iwasawa.diagonalUnits (adjacentDiagonal ℝ i j (-1) (-1)) = _
    rw [transvection_mul_diagonalUnits]
    simp [adjacentDiagonal, hne.symm]
  have hac (t : ℝ) : Commute (k (-π)) (a t) := by
    rw [hkneg, Commute.inv_left_iff]
    apply commute_realLift hp (k π) ha ha₀ _ t
    intro s
    rw [hc, haproj]
    apply Commute.map _ (P.inclusion r)
    unfold realAnglePositiveCoroot
    exact (Commute.all _ _).map Iwasawa.diagonalUnits
  have hshift : k (-(π / 2)) = k (-π) * k (π / 2) := by
    rw [← hkadd, show -(π / 2) = -π + π / 2 by ring]
  rw [hshift, mul_assoc, hchart θ hθ, ← mul_assoc (k (-π)) (x _),
    (hxc _).eq, mul_assoc (x _) (k (-π)), ← mul_assoc (k (-π)) (a _),
    (hac _).eq, mul_assoc (a _), ← hkadd, sub_eq_add_neg, add_comm (-π) θ]

omit [Field K] [NumberField K] [TopologicalSpace E] [IsTopologicalGroup E] in
/-- The cotangent substitution for the negative quarter-turn. -/
theorem realRankOneIntegral_eq_opposite_angleIntegral
    (k x a : ℝ → E) (F : ℂ → E → ℂ) (g : E)
    (hchart : ∀ θ ∈ Ioo 0 π, k (-(π / 2)) * x (cotan θ) =
      x (-Real.cos θ * Real.sin θ) * (a (Real.log (Real.sin θ)) * k (θ - π)))
    (hU : ∀ u t y, F u (x t * y) = F u y)
    (hA : ∀ u t y, F u (a t * y) = Complex.exp ((u + 1) * (t : ℂ)) * F u y)
    (hflat : ∀ u θ, F u (k θ * g) = F 0 (k θ * g)) (u : ℂ) :
    (∫ y : ℝ, F u (k (-(π / 2)) * x y * g)) =
      ∫ θ in Ioo 0 π, angleIntegrand (fun t => F 0 (k (t - π) * g)) u θ := by
  have hangle : π / 2 - π = -(π / 2) := by ring
  simpa only [hangle] using
    realRankOneIntegral_eq_angleIntegral (fun t => k (t - π)) x a F g
      (fun θ hθ => by simpa only [hangle] using hchart θ hθ)
      hU hA (fun v θ => hflat v (θ - π)) u

end Langlands.KazhdanPatterson
