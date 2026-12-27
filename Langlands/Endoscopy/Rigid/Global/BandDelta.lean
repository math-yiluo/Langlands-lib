import Langlands.Endoscopy.Rigid.Global.GeometricLocalization
import Langlands.Endoscopy.Rigid.TateNakayama

/-! # Coordinate points of the finite global band -/

noncomputable section

namespace Langlands.Endoscopy.Rigid.Global.LevelPoints

open Galois Numerator

universe u w

variable {F : Type u} [Field F] [NumberField F]
  (ι : PlaceEmbeddings F (AlgebraicClosure F)) (i : Index F)
  {R : Type w} [CommRing R] (v : Place F)

/-- Evaluation of the character coordinate at a root of unity. -/
def delta (θ : i.level.Quot) (x : Rˣ) (hx : x ^ (i.level.order : ℕ) = 1) :
    LevelPoints ι i R :=
  ofEval (fun φ => x ^ num i.level.order (φ.val v θ)) (by
    refine (Numerator.pow_eq hx (b := 0) ?_).trans (pow_zero _)
    rw [fraction_num ((0 : M ι i).property.2.1 v θ), map_zero]; rfl) (by
    intro φ ψ
    rw [← pow_add]
    apply Numerator.pow_eq hx
    rw [map_add, fraction_num ((φ + ψ).property.2.1 v θ), fraction_num (φ.property.2.1 v θ),
      fraction_num (ψ.property.2.1 v θ)]
    rfl)

variable {ι i v} {j : Index F}

theorem delta_eval {θ : i.level.Quot} {x : Rˣ} {hx : x ^ (i.level.order : ℕ) = 1} (φ : M ι i) :
    (delta ι i v θ x hx).eval φ = x ^ num i.level.order (φ.val v θ) := rfl

theorem delta_outside (hv : v ∉ i.places) (θ : i.level.Quot) (x : Rˣ)
    (hx : x ^ (i.level.order : ℕ) = 1) : delta ι i v θ x hx = 1 := by
  apply LevelPoints.ext
  intro φ
  rw [delta_eval, one_eval]
  refine (Numerator.pow_eq hx (b := 0) ?_).trans (pow_zero _)
  rw [fraction_num (φ.property.2.1 v θ), map_zero, φ.property.1 v hv]

theorem delta_mul (θ : i.level.Quot) {x y : Rˣ} (hx : x ^ (i.level.order : ℕ) = 1)
    (hy : y ^ (i.level.order : ℕ) = 1) :
    delta ι i v θ (x * y) (by rw [mul_pow, hx, hy, one_mul]) =
      delta ι i v θ x hx * delta ι i v θ y hy := by
  apply LevelPoints.ext
  intro φ
  rw [mul_eval, delta_eval, delta_eval, delta_eval, mul_pow]

theorem transition_delta (h : i ≤ j) (θ : j.level.Quot) {x y : Rˣ}
    (hx : x ^ (i.level.order : ℕ) = 1) (hy : y ^ (j.level.order : ℕ) = 1)
    (he : y ^ ((j.level.order : ℕ) / (i.level.order : ℕ)) = x) :
    transition ι R h (delta ι j v θ y hy) = delta ι i v (quotMap h.1 θ) x hx := by
  apply LevelPoints.ext
  intro φ
  rw [transition_eval, delta_eval, delta_eval, ← he, ← pow_mul]
  apply Numerator.pow_eq hy
  rw [fraction_scale h.1.2, fraction_num (φ.property.2.1 v _),
    fraction_num ((inflate ι h φ).property.2.1 v θ), inflate_apply]

theorem smul_delta (σ : Gal(AlgebraicClosure F/F)) (θ : i.level.Quot)
    {x : (AlgebraicClosure F)ˣ} (hx : x ^ (i.level.order : ℕ) = 1) :
    σ • delta ι i v θ x hx = delta ι i v (σ • θ) (σ • x) (by rw [← smul_pow', hx, smul_one]) := by
  apply LevelPoints.ext
  intro φ
  rw [smul_eval, delta_eval, delta_eval, M.smul_val, inv_inv, smul_pow']

theorem levelLocalization_delta (x : (AlgebraicClosure (Completion v))ˣ)
    (hx : x ^ (i.level.order : ℕ) = 1) :
    levelLocalization ι i v (levelDelta (i.atPlace ι v) x hx) = delta ι i v 1 x hx := by
  classical
  apply LevelPoints.ext
  intro φ
  rw [levelLocalization_eval, delta_eval]
  change ∏ τ : (i.atPlace ι v).Quot, (if τ = 1 then x else 1) ^
    num i.level.order (φ.val v (i.incl ι v τ)) = _
  rw [Finset.prod_eq_single 1]
  · rw [ite_eq_left rfl, map_one]
  · intro τ _ hτ
    simp only [ite_eq_right hτ, one_pow]
  · simp

theorem geometricLocalization_delta {x : (AlgebraicClosure F)ˣ}
    (hx : x ^ (i.level.order : ℕ) = 1) {y : (AlgebraicClosure (Completion v))ˣ}
    (hy : y ^ (i.level.order : ℕ) = 1) (he : embedding ι v (x : AlgebraicClosure F) = y)
    (z : U (Completion v) (AlgebraicClosure (Completion v)))
    (hz : levelProj (i.atPlace ι v) z = levelDelta (i.atPlace ι v) y hy) :
    proj ι i _ (geometricLocalization ι v z) = delta ι i v 1 x hx := by
  apply (extendEquiv ι i v).injective
  rw [proj_geometricLocalization, MulEquiv.apply_symm_apply, hz, levelLocalization_delta]
  apply LevelPoints.ext
  intro φ
  apply Units.ext
  rw [extendEquiv_eval, delta_eval, delta_eval, Units.val_pow_eq_pow_val,
    Units.val_pow_eq_pow_val, map_pow, he]

end Langlands.Endoscopy.Rigid.Global.LevelPoints
