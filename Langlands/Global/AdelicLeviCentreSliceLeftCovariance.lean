import Langlands.Global.AdelicLeviCentreSliceDifferential
import Langlands.Automorphic.GroupSchemeAutomorphicLeftTranslation

/-! # Left covariance of the Levi centre action on full adelic slices -/

noncomputable section

open AlgebraicGeometry CategoryTheory
open scoped CategoryTheory.MonObj

set_option autoImplicit false
set_option quotPrecheck false

namespace Langlands.Global

open GroupScheme AdelicGroupPoints InfiniteAdelicGroupPoints Automorphic.GroupSchemeFunctions

variable {F : Type} [Field F] [NumberField F]
  {M : GroupScheme (Spec (CommRingCat.of F))} [IsAffine M.X.left]
  {d : ℕ} (hsmooth : SmoothOfRelativeDimension d M.X.hom)
  (hcalc : AdelicDifferentialCommutator F M hsmooth)
  {A : Type*} [Group A] (j : AdelicGroupPoints F M →* A)
  {z : AdelicEnvelopingCenter F M hsmooth} {f df : A → ℂ}

local notation "Mₐ" => AdelicGroupPoints F M
local notation "M∞" => InfiniteAdelicGroupPoints F M
local notation "Mf" => FiniteAdelicGroupPoints F M
local notation "j∞" => j.comp (ofInfinite F M).toMonoidHom
local notation "S" => InfinitePlotSmoothFunctions F M
local notation "Dz" => plotSmoothEnvelopingAction F M hsmooth hcalc z.val

variable {hsmooth hcalc j}

set_option maxHeartbeats 2600000 in
/-- Any left scalar covariance of the original function under a full
adelic Levi point is preserved by the Levi-centre left-increment action.
In particular this transfers invariance under rational Levi points. -/
theorem HasLeviCentreLeftAction.levi_mul
    (h : HasLeviCentreLeftAction hsmooth hcalc j∞ z f df)
    (hM : IsConnectedReductive M) (a : Mₐ) (c : ℂ)
    (ha : ∀ x : A, f (j a * x) = c * f x) :
    ∀ x : A, df (j a * x) = c * df x := by
  intro x
  let b := finite F M a
  let m₀ := infinite F M a
  let xb := j (ofFinite F M b) * x
  obtain ⟨hb, _⟩ := h xb
  obtain ⟨hx, hx₁⟩ := h x
  let fb : S := ⟨_, hb⟩
  let fx : S := ⟨_, hx⟩
  have haDecomp : a = ofInfinite F M m₀ * ofFinite F M b := by
    rw [ofInfinite_eq_pair, ofFinite_eq_pair, AdelicGroupPoints.pair_mul, mul_one, one_mul]
    exact (pair_projections F M a).symm
  have hprod (u : M∞) : j∞ (m₀ * u) * xb = j a * (j∞ u * x) := by
    change j (ofInfinite F M (m₀ * u)) * (j (ofFinite F M b) * x) =
      j a * (j (ofInfinite F M u) * x)
    rw [haDecomp]
    simp only [map_mul, mul_assoc]
    have hcomm : Commute (j (ofInfinite F M u)) (j (ofFinite F M b)) :=
      (factors_commute F M u b).map j
    congr 1
    rw [← mul_assoc, ← mul_assoc, hcomm.eq]
  have he : plotSmoothLeftTranslation F M m₀ fb = c • fx := by
    apply Subtype.ext
    funext u
    change f (j∞ (m₀ * u) * xb) = c * f (j∞ u * x)
    rw [hprod, ha]
  have hfb := h.slice hM xb m₀ hb
  have harg : j∞ m₀ * xb = j a * x := by
    change j (ofInfinite F M m₀) * (j (ofFinite F M b) * x) = _
    rw [← mul_assoc, ← map_mul, ← haDecomp]
  rw [harg] at hfb
  have hc := congrArg (fun q : S => q.val 1)
    (plotSmoothEnvelopingAction_leftTranslation hcalc m₀ z.val fb)
  rw [he, map_smul] at hc
  change c * (Dz fx).val 1 = (Dz fb).val (m₀ * 1) at hc
  rw [mul_one] at hc
  exact hfb.trans (hc.symm.trans (congrArg (c * ·) hx₁.symm))

end Langlands.Global
