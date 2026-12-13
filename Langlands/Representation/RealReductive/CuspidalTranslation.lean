import Langlands.Representation.RealReductive.CuspidalCartanMoment
import Langlands.Representation.RealReductive.ConjugationAverageSchwartz
import Langlands.Representation.RealReductive.SphericalXiWeightTranslation

set_option autoImplicit false

namespace Langlands.RealReductive.RealReductiveGroup

open scoped ENNReal

universe u v

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
    [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
    {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {R : RealReductiveGroup 𝔸 G}

/-- Left translation acts by the adjoint representation on the right-invariant word. -/
theorem mixedInvariantDerivative_mul_left (a : R.zeroGroup) (f : R.zeroGroup → ℂ)
    (l r : List R.zeroGroupLieAlgebra) :
    R.mixedInvariantDerivative l r (fun x => f (a * x)) =
      fun x => R.mixedInvariantDerivative l (r.map (R.zeroAd a)) f (a * x) := by
  unfold mixedInvariantDerivative
  induction l with
  | cons X l ih =>
    funext x
    simp only [List.foldr_cons, ih, leftInvariantDerivative, mul_assoc]
  | nil =>
    simp only [List.foldr_nil]
    induction r with
    | nil => rfl
    | cons X r ih =>
      funext x
      simp only [List.foldr_cons, List.map_cons, ih, rightInvariantDerivative,
        zeroGroupExp_smul_zeroAd, mul_assoc, inv_mul_cancel_left]

/-- The left translate of a Schwartz function is Schwartz for the same coordinates. -/
theorem schwartzSpace.mul_left {d : R.IwasawaCoordinates} {f : R.zeroGroup → ℂ}
    (hf : schwartzSpace d f) (hI : R.IsInnerType) (a : R.zeroGroup) :
    schwartzSpace d (fun x => f (a * x)) := by
  refine ⟨fun g => ?_, fun l r s hs => ?_⟩
  · simpa only [mul_assoc] using hf.1 (a * g)
  obtain ⟨C, _, hC⟩ := hasCompactTranslateBounds_sphericalWeight hI d hs
    (isCompact_singleton (x := (a : G))) (isCompact_singleton (x := (1 : G)))
  let M := (schwartzDerivativeSeminorm d l (r.map (R.zeroAd a)) s f).toReal
  rw [schwartzDerivativeSeminorm, mixedInvariantDerivative_mul_left]
  refine lt_of_le_of_lt (R.nu_le_of_norm_le d s (A := M * C) ?_) ENNReal.ofReal_lt_top
  intro x
  have hb := HarishChandraSchwartz.norm_le_of_nu
    (Ξ := fun g : R.zeroGroup => sphericalXi d (g : G))
    (σ := fun g : R.zeroGroup => R.cartanLength (g : G))
    (fun g => sphericalXi_pos d _) (fun g => R.cartanLength_nonneg _)
    (hf.2 l (r.map (R.zeroAd a)) s hs).ne (a * x)
  rw [mul_assoc]
  refine hb.trans (mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg)
  simpa only [Subgroup.coe_mul, mul_one] using
    (hC (a := (a : G)) (b := 1) rfl rfl (x : G)).1

/-- Left translate used to test cuspidality at an arbitrary point. -/
def cuspLeftTranslate (a : G) (f : G → ℂ) : G → ℂ := fun x => f (a * x)

/-- On a full group, left translation preserves cuspidality. -/
theorem IsFullGroupCuspForm.mul_left {f : G → ℂ} (hf : R.IsFullGroupCuspForm f)
    (hI : R.IsInnerType) (a : G) : R.IsFullGroupCuspForm (cuspLeftTranslate a f) := by
  obtain ⟨h0, ⟨d, hd⟩, hN⟩ := hf
  refine ⟨h0, ⟨d, hd.mul_left hI ⟨a, by rw [h0]; trivial⟩⟩, ?_⟩
  intro P hP x y _ _ ν hν
  simpa only [cuspLeftTranslate, mul_assoc] using hN P hP (a * x) y ν hν

/-- It suffices to test vanishing of every cusp form at the identity. -/
theorem IsFullGroupCuspForm.eq_zero_of_vanish_one {f : G → ℂ} (hf : R.IsFullGroupCuspForm f)
    (hI : R.IsInnerType) (h : ∀ F : G → ℂ, R.IsFullGroupCuspForm F → F 1 = 0) : f = 0 := by
  funext a
  simpa only [cuspLeftTranslate, mul_one, Pi.zero_apply] using h _ (hf.mul_left hI a)

end Langlands.RealReductive.RealReductiveGroup
