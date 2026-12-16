import Langlands.Representation.RealReductive.SingularCartanSupport

/-! # Exponential germs of the Weyl-normalized character -/

noncomputable section
open LieModule Langlands.Algebra Langlands.Algebra.HarishChandra Langlands.Archimedean
  Langlands.Geometry.Manifold Langlands.LinearLieGroup Filter
open scoped Classical ContDiff Manifold TensorProduct Topology
set_option autoImplicit false
namespace Langlands.RealReductive

section Germ

variable {E F : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
  [AddCommGroup F] [Module ℝ F] [TopologicalSpace F]

/-- Near the origin the function is a linear combination of exponentials of real-linear
forms satisfying `p`. -/
def HasExponentialGerm (p : (E →ₗ[ℝ] ℂ) → Prop) (f : E → ℂ) : Prop :=
  ∃ g ∈ Submodule.span ℂ {u : E → ℂ | ∃ l, p l ∧ u = Complex.exp ∘ l}, f =ᶠ[𝓝 0] g

namespace HasExponentialGerm

variable {p : (E →ₗ[ℝ] ℂ) → Prop} {q : (F →ₗ[ℝ] ℂ) → Prop} {f g : E → ℂ}

theorem congr (hf : HasExponentialGerm p f) (he : f =ᶠ[𝓝 0] g) : HasExponentialGerm p g := by
  obtain ⟨u,hu,he'⟩ := hf
  exact ⟨u,hu,he.symm.trans he'⟩

theorem zero (p : (E →ₗ[ℝ] ℂ) → Prop) : HasExponentialGerm p (0 : E → ℂ) :=
  ⟨0,Submodule.zero_mem _,EventuallyEq.rfl⟩

theorem const_mul (hf : HasExponentialGerm p f) (c : ℂ) :
    HasExponentialGerm p (fun x => c * f x) := by
  obtain ⟨u,hu,he⟩ := hf
  exact ⟨c • u,Submodule.smul_mem _ c hu,he.mono (fun x h => congrArg (c * ·) h)⟩

theorem add (hf : HasExponentialGerm p f) (hg : HasExponentialGerm p g) :
    HasExponentialGerm p (fun x => f x + g x) := by
  obtain ⟨u,hu,he⟩ := hf
  obtain ⟨v,hv,he'⟩ := hg
  exact ⟨u + v,Submodule.add_mem _ hu hv,he.add he'⟩

theorem sum {J : Type*} {f : J → E → ℂ} (s : Finset J) (h : ∀ j ∈ s, HasExponentialGerm p (f j)) :
    HasExponentialGerm p (fun x => ∑ j ∈ s, f j x) := by
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact zero p
  | @insert j s hj ih =>
    simp only [Finset.sum_insert hj]
    exact (h j (Finset.mem_insert_self _ _)).add (ih (fun i hi => h i (Finset.mem_insert_of_mem hi)))

theorem comp (hf : HasExponentialGerm p f) (L : F →ₗ[ℝ] E) (hL : Continuous L)
    (hp : ∀ l, p l → q (l.comp L)) : HasExponentialGerm q (fun x => f (L x)) := by
  obtain ⟨u,hu,he⟩ := hf
  have ht : Tendsto L (𝓝 0) (𝓝 0) := by simpa only [map_zero] using hL.tendsto 0
  refine ⟨u ∘ L, ?_, he.comp_tendsto ht⟩
  clear he
  induction hu using Submodule.span_induction with
  | mem g hg =>
    obtain ⟨l,hl,rfl⟩ := hg
    exact Submodule.subset_span ⟨l.comp L,hp l hl,rfl⟩
  | zero => exact Submodule.zero_mem _
  | add _ _ _ _ hx hy => exact Submodule.add_mem _ hx hy
  | smul a _ _ hx => exact Submodule.smul_mem _ a hx

end HasExponentialGerm
end Germ

namespace RealReductiveGroup
attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace
universe u v
variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] {R : RealReductiveGroup A G} {h : LieSubalgebra ℝ R.lieAlgebra}
private local instance : ChartedSpace R.lieAlgebra G := R.expChartedSpace
private local instance : LieGroup 𝓘(ℝ, R.lieAlgebra) ∞ G := R.lieGroup ∞
private local instance : LieGroup 𝓘(ℝ, R.lieAlgebra) (minSmoothness ℝ 3) G := R.lieGroup _
local notation "H" => R.cartanSliceSubalgebra h
local notation "W" => rootReflectionGroup H

set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 150000

/-- Real forms representing the specified infinitesimal character on a given Cartan. -/
def RepresentsCartanCharacter (R : RealReductiveGroup A G) {h : LieSubalgebra ℝ R.lieAlgebra}
    (hh : R.IsCartanSubalgebra h) (χ : R.envelopingCenter →ₐ[ℂ] ℂ) (l : h →ₗ[ℝ] ℂ) : Prop :=
  R.cartanSliceParameterCharacter hh (R.cartanSliceForm h l) = χ

private theorem restrict_form (l : h →ₗ[ℝ] ℂ) : R.cartanSliceRestrictForm h (R.cartanSliceForm h l) = l := by
  ext1 x
  change R.cartanSliceForm h l (R.cartanSliceEquiv h ((1 : ℂ) ⊗ₜ[ℝ] x)) = _
  rw [R.cartanSliceForm_apply_equiv, LinearMap.liftBaseChange_tmul, one_smul]

variable {χ : R.envelopingCenter →ₐ[ℂ] ℂ} {ν : (R.cartanSliceSubalgebra h) →ₗ[ℂ] ℂ} {X : (R.cartanSliceSubalgebra h)}
  (B : SortedWeightBasis (R.cartanSliceSubalgebra h) X) (C : WeightBasis (R.cartanSliceSubalgebra h)) (b : R.cartanSubgroup h)

private theorem exponentialGerm_iff_orbit [Fintype W] (hh : R.IsCartanSubalgebra h)
    (hν : R.cartanSliceParameterCharacter hh ν = χ) (f : h → ℂ) :
    HasExponentialGerm (R.RepresentsCartanCharacter hh χ) f ↔
      ∃ c : W → ℂ, ∀ᶠ x in 𝓝 (0 : h), f x =
        ∑ w : W, c w * Complex.exp (R.cartanSliceRestrictForm h (w.val ν) x) := by
  let u (w : W) : h → ℂ := Complex.exp ∘ R.cartanSliceRestrictForm h (w.val ν)
  have he : {g : h → ℂ | ∃ l, R.RepresentsCartanCharacter hh χ l ∧ g = Complex.exp ∘ l} =
      Set.range u := by
    ext g
    constructor
    · rintro ⟨l,hl,rfl⟩
      obtain ⟨w,hw⟩ := (R.cartanSliceParameterCharacter_eq_iff hh _ _).mp (hν.trans hl.symm)
      exact ⟨w, by simp only [u, hw, restrict_form]⟩
    · rintro ⟨w,rfl⟩
      obtain ⟨l,hl⟩ := (R.cartanSliceFormEquiv h).surjective (w.val ν)
      change R.cartanSliceForm h l = w.val ν at hl
      refine ⟨l, ((R.cartanSliceParameterCharacter_eq_iff hh _ _).mpr ⟨w,hl.symm⟩).symm.trans hν, ?_⟩
      simp only [u, ← hl, restrict_form]
  unfold HasExponentialGerm
  rw [he]
  constructor
  · rintro ⟨g,hg,heq⟩
    obtain ⟨c,rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp hg
    refine ⟨c, ?_⟩
    filter_upwards [heq] with x hx
    simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, u, Function.comp_apply] using hx
  · rintro ⟨c,hc⟩
    refine ⟨_,(Submodule.mem_span_range_iff_exists_fun ℂ).mpr ⟨c,rfl⟩, ?_⟩
    filter_upwards [hc] with x hx
    simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, u, Function.comp_apply] using hx

theorem eventually_cartanSliceDenominator_eq_sqrt (h₀ : R.zeroGroup = ⊤)
    (hh : R.IsThetaStableCartan h) (hb : R.IsRegular (b : G)) :
    ∃ a : ℂ, a ≠ 0 ∧ ∀ᶠ x in 𝓝 (0 : h), R.cartanSliceDenominator B C b x =
      a * (Real.sqrt |R.weylDiscriminant ((b : G) * R.cartanSlice h x)| : ℂ) := by
  let D (x : h) := R.weylDiscriminant ((b : G) * R.cartanSlice h x)
  have hc : Continuous D := R.continuous_weylDiscriminant.comp
    (continuous_const.mul (R.contMDiff_cartanSlice h).continuous)
  have hD : D 0 ≠ 0 := by unfold D; rw [R.cartanSlice_zero, mul_one]; exact hb
  obtain ⟨ε,hε,hs⟩ := Metric.mem_nhds_iff.mp (hc.continuousAt.eventually_ne hD)
  have hu : IsConnected (Metric.ball (0 : h) ε) :=
    ⟨⟨0,Metric.mem_ball_self hε⟩,(convex_ball (0 : h) ε).isPreconnected⟩
  obtain ⟨a,ha,he⟩ := R.cartanSliceDenominator_eq_const_mul B C b h₀ hh hu
    (y := fun x => x) continuousOn_id hc.abs.sqrt.continuousOn
    (fun _ hx => Real.sqrt_ne_zero'.mpr (abs_pos.mpr (hs hx)))
    (fun x _ => (Real.sq_sqrt (abs_nonneg (D x))).symm)
  exact ⟨a,ha,Filter.eventually_of_mem (Metric.ball_mem_nhds 0 hε) he⟩

/-- At any regular point one can use the absolute Weyl discriminant in place of
the complex denominator and specify the central character in place of an orbit list. -/
theorem hasExponentialGerm_iff_numerator [Fintype W] (h₀ : R.zeroGroup = ⊤)
    (hh : R.IsThetaStableCartan h) (hb : R.IsRegular (b : G))
    (hν : R.cartanSliceParameterCharacter hh.1 ν = χ) (θ : G → ℂ) :
    HasExponentialGerm (R.RepresentsCartanCharacter hh.1 χ) (fun x : h =>
      (Real.sqrt |R.weylDiscriminant ((b : G) * R.cartanSlice h x)| : ℂ) *
        θ ((b : G) * R.cartanSlice h x)) ↔
      ∃ c, R.HasCartanSliceNumerator B (C.rho X) (b : G) θ (fun w : W => w.val ν) c := by
  let F (x : h) := R.cartanSliceDenominator B C b x * θ ((b : G) * R.cartanSlice h x)
  change _ ↔ ∃ c : W → ℂ, ∀ᶠ x in 𝓝 (0 : h), F x =
    ∑ w : W, c w * Complex.exp (R.cartanSliceRestrictForm h (w.val ν) x)
  rw [← exponentialGerm_iff_orbit hh.1 hν]
  obtain ⟨a,ha,he⟩ := eventually_cartanSliceDenominator_eq_sqrt B C b h₀ hh hb
  constructor
  · intro hf
    refine (hf.const_mul a).congr ?_
    filter_upwards [he] with x hx
    simp only [F,hx,mul_assoc]
  · intro hf
    refine (hf.const_mul a⁻¹).congr ?_
    filter_upwards [he] with x hx
    simp only [F,hx,mul_assoc,inv_mul_cancel_left₀ ha]

/-- A sufficient condition for simple Cartan expansions using only real-linear
forms on the real Cartan and absolute Weyl normalization. -/
theorem hasSimpleCartanExpansions_of_exponentialGerm (h₀ : R.zeroGroup = ⊤) {θ : G → ℂ}
    (hf : ∀ (t : LieSubalgebra ℝ R.lieAlgebra) (ht : R.IsThetaStableCartan t)
      (y : R.cartanSubgroup t), R.IsRegular (y : G) →
      HasExponentialGerm (R.RepresentsCartanCharacter ht.1 χ) (fun x : t =>
        (Real.sqrt |R.weylDiscriminant ((y : G) * R.cartanSlice t x)| : ℂ) *
          θ ((y : G) * R.cartanSlice t x))) : R.HasSimpleCartanExpansions θ χ := by
  intro t ht μ hμ X₀ _ B₀ C₀ _ g hg hfix
  let y : R.cartanSubgroup t := ⟨⟨g, by rw [h₀]; exact Subgroup.mem_top _⟩, R.mem_cartanSubgroup.mpr hfix⟩
  exact (hasExponentialGerm_iff_numerator B₀ C₀ y h₀ ht hg hμ θ).mp (hf t ht y hg)

end RealReductiveGroup
end Langlands.RealReductive
