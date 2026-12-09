import Langlands.Analysis.CompactManifoldVectorIntegral
import Langlands.Geometry.Manifold.BoundarylessOneParameterSubgroup
import Langlands.Geometry.Manifold.SmoothGroupDifferential
import Langlands.Representation.Archimedean.CompactManifoldTestAverage

/-! # Left-invariant differentiation of compact test averages -/

open Filter Function Langlands.Analysis Langlands.Geometry.Manifold MeasureTheory Set
open scoped ContDiff Manifold Topology

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Archimedean

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {G : Type*} [Group G] [TopologicalSpace G] [ChartedSpace H G] [LieGroup I ∞ G]

local notation "𝔤" => GroupLieAlgebra I G
local notation "Test" => ManifoldTestFunction I G

theorem tsupport_groupDirectionalValue_subset (X : 𝔤) (f : G → ℂ) :
    tsupport (groupDirectionalValue I X f) ⊆ tsupport f := by
  let : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  apply closure_minimal _ (isClosed_tsupport f)
  intro g hg
  by_contra hn
  have hc : Continuous (fun y : G ↦ g * y) := continuous_const.mul continuous_id
  have ht : Tendsto (fun y : G ↦ g * y) (𝓝 1) (𝓝 g) := by
    simpa only [mul_one] using hc.tendsto (1 : G)
  have hng : ∀ᶠ y in 𝓝 g, y ∈ (tsupport f)ᶜ := (isClosed_tsupport f).isOpen_compl.mem_nhds hn
  have he : (fun y : G ↦ f (g * y)) =ᶠ[𝓝 1] fun _ ↦ 0 :=
    (ht.eventually hng).mono fun _ hy ↦ image_eq_zero_of_notMem_tsupport hy
  exact hg (by rw [groupDirectionalValue, mvfderiv, he.mfderiv_eq, mfderiv_const]; rfl)

/-- Differentiate a test in a left-invariant direction, preserving its
compact support. -/
noncomputable def leftInvariantTestDerivative (X : 𝔤) : Module.End ℂ Test where
  toFun f := ⟨groupDirectionalValue I X f, contMDiff_groupDirectionalValue I X f.contMDiff,
    f.hasCompactSupport.of_isClosed_subset (isClosed_tsupport _)
      (tsupport_groupDirectionalValue_subset I X f)⟩
  map_add' f q := Subtype.ext (funext fun g ↦
    groupDirectionalValue_add I X f.contMDiff q.contMDiff g)
  map_smul' c f := Subtype.ext (funext fun g ↦
    groupDirectionalValue_const_smul I X c f.contMDiff g)

@[simp]
theorem leftInvariantTestDerivative_apply (X : 𝔤) (f : Test) (g : G) :
    (leftInvariantTestDerivative I X f : G → ℂ) g = groupDirectionalValue I X f g :=
  rfl

theorem tsupport_leftInvariantTestDerivative_subset (X : 𝔤) (f : Test) :
    tsupport (leftInvariantTestDerivative I X f : G → ℂ) ⊆ tsupport (f : G → ℂ) :=
  tsupport_groupDirectionalValue_subset I X f

variable [I.Boundaryless] [CompleteSpace E] [T2Space G]

local notation "γ(" X ")" => (fun t : ℝ ↦ boundarylessOneParameterSubgroup X (Multiplicative.ofAdd t))

theorem hasDerivAt_comp_rightOneParameter (X : 𝔤) (f : G → ℂ)
    (hf : ContMDiff I 𝓘(ℝ, ℂ) ∞ f) (g : G) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ f (g * γ(X) s)) (groupDirectionalValue I X f (g * γ(X) t)) t := by
  let u := fun y : G ↦ f (g * y)
  have hu : ContMDiff I 𝓘(ℝ, ℂ) ∞ u := hf.comp (contMDiff_const.mul contMDiff_id)
  have hγ := (isMIntegralCurve_boundarylessOneParameterSubgroup X).isMIntegralCurveAt t
  have h := ((hu (γ(X) t)).mdifferentiableAt (by simp)).hasMFDerivAt.comp t hγ.hasMFDerivAt
  have h' : HasFDerivAt (fun s : ℝ ↦ f (g * γ(X) s))
      ((mvfderiv I u (γ(X) t)).comp
        ((1 : ℝ →L[ℝ] ℝ).smulRight (mulInvariantVectorField X (γ(X) t)))) t :=
    h.hasFDerivAt
  have hvalue : mvfderiv I u (γ(X) t) (mulInvariantVectorField X (γ(X) t)) =
      groupDirectionalValue I X f (g * γ(X) t) := by
    rw [← groupDirectionalValue_eq_invariant I X hu]
    exact groupDirectionalValue_leftTranslation I X g f _
  simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.smulRight_apply,
    one_apply_eq_self, one_smul, hvalue] using h'.hasDerivAt

variable [FiniteDimensional ℝ E] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  {K : Subgroup G} [CompactSpace K] (ν : Measure K) [IsFiniteMeasure ν]

/-- Differentiating a compact left average in a left-invariant direction is
the compact left average of that derivative. -/
theorem leftInvariantTestDerivative_leftAverage (X : 𝔤) (f : Test) (a : C(K, ℂ)) :
    leftInvariantTestDerivative I X (leftAverageManifoldTest I ν f a) =
      leftAverageManifoldTest I ν (leftInvariantTestDerivative I X f) a := by
  let : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  apply Subtype.ext
  funext g
  let b := leftAverageManifoldTest I ν f a
  let p (t : ℝ) (k : K) := a k * (f : G → ℂ) ((k : G)⁻¹ * g * γ(X) t)
  let p' (t : ℝ) (k : K) := a k * groupDirectionalValue I X f ((k : G)⁻¹ * g * γ(X) t)
  let D (t : ℝ) (k : K) : ℝ →L[ℝ] ℂ := (1 : ℝ →L[ℝ] ℝ).smulRight (p' t k)
  have hγ : Continuous γ(X) := (isMIntegralCurve_boundarylessOneParameterSubgroup X).continuous
  have hpath : Continuous fun z : ℝ × K ↦ (z.2 : G)⁻¹ * g * γ(X) z.1 :=
    (((continuous_subtype_val.comp continuous_snd).inv).mul continuous_const).mul
      (hγ.comp continuous_fst)
  have hp : Continuous (uncurry p) :=
    (a.continuous.comp continuous_snd).mul (f.contMDiff.continuous.comp hpath)
  have hp' : Continuous (uncurry p') := (a.continuous.comp continuous_snd).mul
    ((contMDiff_groupDirectionalValue I X f.contMDiff).continuous.comp hpath)
  have hD : Continuous (uncurry D) := (ContinuousLinearMap.smulRightL ℝ ℝ ℂ 1).continuous.comp hp'
  have hpd (t : ℝ) (k : K) : HasFDerivAt (fun s ↦ p s k) (D t k) t :=
    ((hasDerivAt_comp_rightOneParameter I X f f.contMDiff ((k : G)⁻¹ * g) t).const_mul
      (a k)).hasFDerivAt
  have hd := Langlands.Analysis.CompactManifoldVectorIntegral.hasFDerivAt_integral ν isOpen_univ
    hp.continuousOn hD.continuousOn (fun t _ k ↦ hpd t k) (p := 0) (mem_univ (0 : ℝ))
  have hDint : Integrable (D 0) ν :=
    (hD.comp (continuous_const.prodMk continuous_id)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hd' := hd.hasDerivAt
  rw [ContinuousLinearMap.integral_apply hDint] at hd'
  have hb := hasDerivAt_comp_rightOneParameter I X b b.contMDiff g 0
  have hγ0 : γ(X) 0 = (1 : G) := map_one _
  have hb' : HasDerivAt (fun t ↦ ∫ k, p t k ∂ν) (groupDirectionalValue I X b g) 0 := by
    rw [show (fun t ↦ ∫ k, p t k ∂ν) = (fun t ↦ (b : G → ℂ) (g * γ(X) t)) by
      funext t
      simp only [b, leftAverageManifoldTest_apply, p, mul_assoc]]
    simpa only [hγ0, mul_one] using hb
  have heq := hb'.unique hd'
  change groupDirectionalValue I X b g = _
  rw [heq, leftAverageManifoldTest_apply]
  simp only [D, p', ContinuousLinearMap.smulRight_apply, one_apply_eq_self, one_smul,
    hγ0, mul_one, leftInvariantTestDerivative_apply]

omit [CompleteSpace E] in
/-- A compact left average stays supported in any closed set stable under
left multiplication by the averaging subgroup. -/
theorem tsupport_leftAverageManifoldTest_subset {C : Set G} (hC : IsClosed C)
    (hstable : ∀ (k : K) {g}, g ∈ C → (k : G) * g ∈ C)
    (f : Test) (hf : tsupport (f : G → ℂ) ⊆ C) (a : C(K, ℂ)) :
    tsupport (leftAverageManifoldTest I ν f a : G → ℂ) ⊆ C := by
  apply closure_minimal _ hC
  intro g hg
  by_contra hn
  have hzero (k : K) : (f : G → ℂ) ((k : G)⁻¹ * g) = 0 := by
    apply image_eq_zero_of_notMem_tsupport
    intro hk
    exact hn (by simpa only [mul_inv_cancel_left] using hstable k (hf hk))
  exact hg (by simp only [leftAverageManifoldTest_apply, hzero, mul_zero, integral_zero])

end Langlands.Archimedean
