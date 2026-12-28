import Langlands.Endoscopy.Rigid.Global.TransitionPairing
import Langlands.Endoscopy.Rigid.Global.RatioTransitionStatement

/-! # Comparing finite cups after transition -/

noncomputable section

namespace Langlands.Endoscopy.Rigid.Global

open Galois

universe u

variable {F : Type u} [Field F] [NumberField F]
    {ι : PlaceEmbeddings F (AlgebraicClosure F)} {i j : Index F}

local notation "Γ" => Gal(AlgebraicClosure F/F)
local notation "K" => AlgebraicClosure F

namespace Index.CupTransition

private theorem fiber_at (h : i ≤ j) (f : j.PlacesAbove ι → Kˣ) (q : i.level.Quot)
    (v : ↥i.places) : fiberProd ι h f (i.placeAt ι q v) =
      ∏ r ∈ fibre h.1 q, f (j.placeAt ι r (upPlace h v)) := by
  apply fiberProd_eq h f (i.placeAt ι q v) q
  change QuotientGroup.mk q = (QuotientGroup.mk (q * 1) : i.Above ι v.val)
  rw [mul_one]

/-- On rows the product over quotient fibres comes from the product on place ratios. -/
theorem push_row (h : i ≤ j) (v₀ : ↥i.places) (y : j.PlaceRatios ι) :
    push h (row (upPlace h v₀) y) = row v₀
      (pushRatios ι h y ^ (j.level.order.val / i.level.order.val)) := by
  obtain ⟨_, f, rfl⟩ := y
  change push h (row (upPlace h v₀) (PlaceRatios.ofFunction f)) = row v₀
    (pushRatios ι h (PlaceRatios.ofFunction f) ^ _)
  rw [pushRatios_ofFunction, map_pow]
  funext q v
  rw [push_apply, Finset.prod_pow, Pi.pow_apply, Pi.pow_apply]
  congr 1
  change (∏ r ∈ fibre h.1 q, f (j.placeAt ι r (upPlace h v)) /
    f (j.placeAt ι r (upPlace h v₀))) =
      fiberProd ι h f (i.placeAt ι q v) / fiberProd ι h f (i.placeAt ι q v₀)
  rw [Finset.prod_div_distrib, fiber_at, fiber_at]

omit [NumberField F] in
private theorem diff_div (e f : Γ → Grid i) (σ τ : Γ) :
    diff (fun γ => e γ / f γ) σ τ = diff e σ τ / diff f σ τ := by
  simp only [diff, map_div]
  rw [div_mul_div_comm, div_div_div_comm]

private theorem diff_push (h : i ≤ j) (e : Γ → Grid j) (σ τ : Γ) :
    diff (fun γ => push h (e γ)) σ τ = push h (diff e σ τ) := by
  rw [diff, diff, map_div, map_mul, push_act]

private theorem diff_beta (v₀ : ↥i.places) (d : i.RatioLift ι) (σ τ : Γ) :
    diff (beta v₀ d ∘ i.quotient) σ τ = raw v₀ d σ τ *
      row v₀ (d.root (i.quotient σ) (i.quotient τ)) := by
  rw [raw_eq, div_mul_eq_div_div, div_mul_cancel, diff, mul_comm]
  rfl

private def ratioDiff (u : j.level.Quot → i.PlaceRatios ι) (σ τ : Γ) : i.PlaceRatios ι :=
  u (j.quotient σ) * (σ • u (j.quotient τ)) / u (j.quotient (σ * τ))

private theorem diff_row (v₀ : ↥i.places) (u : j.level.Quot → i.PlaceRatios ι) (σ τ : Γ) :
    diff (fun γ => row v₀ (u (j.quotient γ))) σ τ = row v₀ (ratioDiff u σ τ) := by
  rw [diff, ratioDiff, map_div, map_mul (row v₀), row_smul]

/-- The extra factor in comparing the two differentials. -/
private def extra (h : i ≤ j) (a : i.RatioCocycle ι) (A : j.RatioCocycle ι)
    (u : j.level.Quot → i.PlaceRatios ι) (σ τ : Γ) : i.PlaceRatios ι :=
  a.lift.root (i.quotient σ) (i.quotient τ) /
    (pushRatios ι h (A.lift.root (j.quotient σ) (j.quotient τ)) ^
      (j.level.order.val / i.level.order.val)) / ratioDiff u σ τ

private theorem extra_pow (h : i ≤ j) (a : i.RatioCocycle ι) (A : j.RatioCocycle ι)
    (t u : j.level.Quot → i.PlaceRatios ι) (hu : ∀ r, u r ^ i.level.order.val = t r)
    (ht : ∀ (σ : Γ) r, a.a (i.quotient σ) (quotMap h.1 r) * t (j.quotient σ * r) =
      t (j.quotient σ) * (σ • t r) * pushRatios ι h (A.a (j.quotient σ) r))
    (σ τ : Γ) : extra h a A u σ τ ^ i.level.order.val = 1 := by
  rw [extra, div_pow, div_pow, a.lift_pow, ← pow_mul, Nat.div_mul_cancel h.1.2,
    ← map_pow, A.lift_pow, ratioDiff, div_pow, mul_pow, ← smul_pow', hu, hu, hu,
    map_mul, div_eq_one, div_eq_div_iff_mul_eq_mul]
  exact ht σ (j.quotient τ)

/-- Compare the two contractions and divide out the chosen roots of the change of
arithmetic representative. -/
private def compareBeta (h : i ≤ j) (v₀ : ↥i.places) (a : i.RatioCocycle ι) (A : j.RatioCocycle ι)
    (u : j.level.Quot → i.PlaceRatios ι) (r : j.level.Quot) : Grid i :=
  beta v₀ a.lift (quotMap h.1 r) / push h (beta (upPlace h v₀) A.lift r) / row v₀ (u r)

private theorem diff_compareBeta (h : i ≤ j) (v₀ : ↥i.places) (a : i.RatioCocycle ι)
    (A : j.RatioCocycle ι) (u : j.level.Quot → i.PlaceRatios ι) (σ τ : Γ) :
    diff (compareBeta h v₀ a A u ∘ j.quotient) σ τ =
      raw v₀ a.lift σ τ / push h (raw (upPlace h v₀) A.lift σ τ) *
        row v₀ (extra h a A u σ τ) := by
  change diff (fun γ => (beta v₀ a.lift ∘ i.quotient) γ /
    push h ((beta (upPlace h v₀) A.lift ∘ j.quotient) γ) / row v₀ (u (j.quotient γ))) σ τ = _
  rw [diff_div, diff_div, diff_push, diff_beta, diff_beta, diff_row, map_mul, push_row,
    mul_div_mul_comm, mul_div_assoc, extra, map_div, map_div]

private theorem push_pow (h : i ≤ j) {y : Grid j} (hy : y ^ j.level.order.val = 1) :
    push h y ^ i.level.order.val = 1 := by
  funext q v
  rw [Pi.pow_apply, Pi.pow_apply, push_apply, ← Finset.prod_pow]
  refine Finset.prod_eq_one fun r _ => ?_
  rw [← pow_mul, Nat.div_mul_cancel h.1.2, coord_pow hy]

private theorem continuous_point (ι : PlaceEmbeddings F K) {b : Γ → Grid i}
    (hb : IsLocallyConstant b) (ht : ∀ σ, b σ ^ i.level.order.val = 1) :
    Continuous fun σ => point ι (b σ) (ht σ) := by
  apply IsLocallyConstant.continuous
  rw [IsLocallyConstant.iff_eventually_eq]
  intro σ
  filter_upwards [hb.eventually_eq σ] with τ hτ
  apply LevelPoints.ext
  intro φ
  rw [point_eval, point_eval, hτ]

private theorem class_eq (h : i ≤ j) (v₀ : ↥i.places) (a : i.RatioCocycle ι)
    (A : j.RatioCocycle ι) (u : j.level.Quot → i.PlaceRatios ι)
    (hw : ∀ σ τ, extra h a A u σ τ ^ i.level.order.val = 1)
    (c : i.PlacesAbove ι) (C : j.PlacesAbove ι) :
    (a.lift.finiteCup c).toClass = (A.lift.finiteCup C).toClass.down h := by
  have he (σ τ : Γ) : diff (compareBeta h v₀ a A u ∘ j.quotient) σ τ ^ i.level.order.val = 1 := by
    rw [diff_compareBeta, mul_pow, div_pow, raw_pow, push_pow h (raw_pow _ _ _ _),
      ← map_pow, hw, map_one, div_one, one_mul]
  obtain ⟨b, hb, ht, hd⟩ := correct _ he
  rw [LevelCocycle.down_toClass]
  apply Quotient.sound
  refine ⟨fun σ => point ι (b σ) (ht σ), continuous_point ι hb ht, fun σ τ => ?_⟩
  apply LevelPoints.ext
  intro φ
  have hw' : pairing φ (row v₀ (extra h a A u σ τ)) = 1 :=
    pairing_row v₀ ⟨_, hw σ τ⟩ φ
  have heval := congrArg (pairing φ) (hd σ τ)
  rw [diff_compareBeta, diff, map_div, map_mul, map_mul, hw', mul_one, map_div,
    pairing_act, pairing_push h (raw_pow _ _ _ _), pairing_raw v₀ a.lift c,
    pairing_raw (upPlace h v₀) A.lift C, div_eq_div_iff_mul_eq_mul] at heval
  change ((a.lift.finiteCup c).val (σ, τ) * point ι _ (ht (σ * τ))).eval φ =
    (point ι _ (ht σ) * (σ • point ι _ (ht τ)) *
      LevelPoints.transition ι K h ((A.lift.finiteCup C).val (σ, τ))).eval φ
  simp only [LevelPoints.mul_eval, LevelPoints.smul_eval, LevelPoints.transition_eval, point_eval]
  exact heval.symm

/-- Compatibility of classes under change of level and a coboundary in place ratios. -/
theorem compare (h : i ≤ j) (hi : i.Admissible ι) (hj : j.Admissible ι)
    (a : i.RatioCocycle ι) (A : j.RatioCocycle ι) (t : j.level.Quot → i.PlaceRatios ι)
    (ht : ∀ (σ : Γ) r, a.a (i.quotient σ) (quotMap h.1 r) * t (j.quotient σ * r) =
      t (j.quotient σ) * (σ • t r) * pushRatios ι h (A.a (j.quotient σ) r)) :
    a.finiteClass hi = (A.finiteClass hj).down h := by
  choose u hu using fun r => PlaceRatios.pow_surjective _ i.level.order.pos (t r)
  exact class_eq h (Classical.choice hi.nonempty_places).1 a A u
    (extra_pow h a A t u hu ht) _ _

end Index.CupTransition

/-- The transition of finite classes for cohomologous place-ratio data. -/
theorem ratioTransition : RatioTransitionStatement.{u} := by
  intro F _ _ ι i j h hi hj a A t ht
  exact (Index.CupTransition.compare h hi hj a A t ht).symm

end Langlands.Endoscopy.Rigid.Global
