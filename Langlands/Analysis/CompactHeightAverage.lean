import Langlands.Representation.Archimedean.CompactRepresentativeDensity
import Mathlib.Analysis.Normed.Module.FiniteDimension

open MeasureTheory
noncomputable section
open Langlands.CompactRepresentativeWeights Langlands.FiniteVectors

namespace Langlands.Analysis.CompactHeightAverage

variable {X Y Z : Type*}

private theorem finite_pairing {V : Type*} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] (v : X → V) (l : Y → Module.Dual ℂ V) :
    FiniteDimensional ℂ (Submodule.span ℂ (Set.range fun y x => l y (v x))) := by
  let T : Module.Dual ℂ V →ₗ[ℂ] (X → ℂ) :=
    { toFun := fun L x => L (v x)
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  apply Submodule.finiteDimensional_of_le (S₂ := T.range)
  apply Submodule.span_le.mpr
  rintro _ ⟨y, rfl⟩
  exact ⟨l y, rfl⟩

private theorem finite_rows [TopologicalSpace X] (g : Y → C(X, ℂ))
    (hg : FiniteDimensional ℂ (Submodule.span ℂ (Set.range fun x y => g y x))) :
    FiniteDimensional ℂ (Submodule.span ℂ (Set.range g)) := by
  let V := Submodule.span ℂ (Set.range fun x y => g y x)
  let v : X → V := fun x => ⟨_, Submodule.subset_span ⟨x, rfl⟩⟩
  let l : Y → Module.Dual ℂ V := fun y => (LinearMap.proj y).domRestrict V
  let W := Submodule.span ℂ (Set.range fun y x => g y x)
  have : FiniteDimensional ℂ W := finite_pairing v l
  let T := ContinuousMap.coeFnLinearMap (α := X) (M := ℂ) ℂ
  let U := Submodule.span ℂ (Set.range g)
  have h : U ≤ W.comap T := by
    apply Submodule.span_le.mpr
    rintro _ ⟨y, rfl⟩
    exact Submodule.subset_span (s := Set.range fun y x => g y x) ⟨y, rfl⟩
  let S : U →ₗ[ℂ] W := (T.domRestrict U).codRestrict W (fun f => h f.2)
  refine FiniteDimensional.of_injective S ?_
  intro a b hab
  exact Subtype.ext (ContinuousMap.ext (congrFun (congrArg Subtype.val hab)))

variable {K : Type*} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
  [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
  (μ : Measure K) [IsFiniteMeasure μ] [μ.IsMulLeftInvariant]

private noncomputable def pairing (a : C(K, ℂ)) : Module.Dual ℂ C(K, ℂ) where
  toFun g := ∫ k, g k * a k ∂μ
  map_add' g h := by
    simp only [ContinuousMap.add_apply, add_mul]
    exact integral_add ((g.continuous.mul a.continuous).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _))
      ((h.continuous.mul a.continuous).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _))
  map_smul' c g := by
    simp only [ContinuousMap.smul_apply, smul_eq_mul, mul_assoc, RingHom.id_apply,
      integral_const_mul]

/-- After writing the argument in compact coordinates, a weighted average of a varying
multiplier times a fixed function of finite translation span has finite parameter span. -/
theorem finite_average (w : C(K, ℂ)) (hw : w ∈ finiteWeights) (f : X → C(K, ℂ))
    (hf : FiniteDimensional ℂ (Submodule.span ℂ (Set.range fun k x => f x k)))
    (a : Z → C(K, ℂ)) (u : X → K) :
    FiniteDimensional ℂ (Submodule.span ℂ (Set.range fun z x =>
      ∫ k, w k * (a z (u x * k) * f x (u x * k)) ∂μ)) := by
  let V := orbitSpan leftRegular w
  let W := Submodule.span ℂ (Set.range f)
  have hV : FiniteDimensional ℂ V := hw
  have hW : FiniteDimensional ℂ W := finite_rows f hf
  have hVW : FiniteDimensional ℂ (V * W) :=
    (Submodule.fg_iff_finiteDimensional _).mp
      ((Module.Finite.iff_fg.mp hV).mul (Module.Finite.iff_fg.mp hW))
  let g : X → ↥(V * W) := fun x => ⟨leftRegular (u x) w * f x,
    Submodule.mul_mem_mul (action_mem_orbitSpan leftRegular (u x) w)
      (Submodule.subset_span ⟨x, rfl⟩)⟩
  let l := fun z => (pairing μ (a z)).domRestrict (V * W)
  have he (z : Z) (x : X) : (∫ k, w k * (a z (u x * k) * f x (u x * k)) ∂μ) = l z (g x) := by
    rw [← integral_mul_left_eq_self (fun k => w k * (a z (u x * k) * f x (u x * k))) (u x)⁻¹]
    change _ = ∫ k, (w ((u x)⁻¹ * k) * f x k) * a z k ∂μ
    apply integral_congr_ae
    filter_upwards with k
    rw [mul_inv_cancel_left]
    ring
  rw [show (fun z x => ∫ k, w k * (a z (u x * k) * f x (u x * k)) ∂μ) =
      (fun z x => l z (g x)) from funext fun z => funext (he z)]
  exact finite_pairing g l

/-- Integration of the product with a continuous weight on the compact group. -/
def weightCLM (w : C(K, ℂ)) : C(K, ℂ) →L[ℂ] ℂ :=
  (pairing μ w).mkContinuous (‖w‖ * μ.real Set.univ) (by
    intro g
    apply (norm_integral_le_of_norm_le_const (C := ‖g‖ * ‖w‖)
      (μ := μ) (f := fun k => g k * w k) (Filter.Eventually.of_forall fun k => ?_)).trans
    · exact le_of_eq (by ring)
    · rw [norm_mul]
      exact mul_le_mul (g.norm_coe_le_norm k) (w.norm_coe_le_norm k) (norm_nonneg _)
        (norm_nonneg _))

omit [μ.IsMulLeftInvariant] [Group K] [IsTopologicalGroup K] in
theorem weightCLM_apply (w g : C(K, ℂ)) : weightCLM μ w g = ∫ k, w k * g k ∂μ := by
  change (∫ k, g k * w k ∂μ) = _
  simp_rw [mul_comm (g _) (w _)]

section Separation

variable [T2Space K] [μ.IsHaarMeasure] [μ.InnerRegularCompactLTTop]

omit [μ.IsMulLeftInvariant] in
/-- Finite left-translation weights detect continuous functions. -/
theorem eq_of_finiteWeights (a b : C(K, ℂ))
    (h : ∀ w ∈ finiteWeights, (∫ k, w k * a k ∂μ) = ∫ k, w k * b k ∂μ) : a = b := by
  let d := a - b
  have hd : ∀ w ∈ finiteWeights, weightCLM μ d w = 0 := by
    intro w hw
    change (∫ k, w k * (a k - b k) ∂μ) = 0
    simp only [mul_sub]
    rw [integral_sub (f := fun k => w k * a k) (g := fun k => w k * b k) ((w.continuous.mul a.continuous).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)) ((w.continuous.mul b.continuous).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)), h w hw, sub_self]
  have hz : (∫ k, (starRingEnd ℂ) (d k) * d k ∂μ) = 0 := by
    have hcl : IsClosed {w | weightCLM μ d w = 0} :=
      isClosed_eq (weightCLM μ d).continuous continuous_const
    exact closure_minimal (fun w hw => hd w hw) hcl
      (Langlands.Archimedean.dense_finiteWeights_of_haar μ (star d))
  have heq : (∫ k, ‖d k‖ ^ 2 ∂μ) = 0 := by
    apply Complex.ofReal_injective
    rw [Complex.ofReal_zero, ← hz, ← integral_complex_ofReal]
    apply integral_congr_ae
    filter_upwards with k
    rw [Complex.conj_mul']
    push_cast
    rfl
  have hc : Continuous fun k => ‖d k‖ ^ 2 := d.continuous.norm.pow 2
  have hz' := (integral_eq_zero_iff_of_nonneg (fun k => sq_nonneg ‖d k‖)
    (hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))).mp heq
  apply ContinuousMap.ext
  intro k
  have hzero : ‖d k‖ ^ 2 = 0 := congrFun ((hc.ae_eq_iff_eq μ continuous_const).mp hz') k
  exact sub_eq_zero.mp (show d k = 0 from by simpa using hzero)

end Separation

variable {G : Type*} [Group G] (i : K →* G)

/-- Weighted right averaging along a compact group homomorphism. -/
def rightAverage (w : C(K, ℂ)) (f : G → ℂ) (x : G) : ℂ :=
  ∫ k, w k * f (x * i k) ∂μ

omit [CompactSpace K] [IsFiniteMeasure μ] in
theorem rightAverage_mul (w : C(K, ℂ)) (f : G → ℂ) (x : G) (u : K) :
    rightAverage μ i w f (x * i u) = rightAverage μ i (leftRegular u w) f x := by
  unfold rightAverage
  rw [← integral_mul_left_eq_self (fun k => w k * f (x * i u * i k)) u⁻¹]
  simp only [leftRegular_apply, mul_assoc, ← map_mul, mul_inv_cancel_left]

variable [TopologicalSpace G] [IsTopologicalGroup G]

theorem finite_rightAverage (hi : Continuous i) (w : C(K, ℂ)) (hw : w ∈ finiteWeights)
    {f : G → ℂ} (hf : Continuous f) :
    FiniteDimensional ℂ (Submodule.span ℂ (Set.range fun k x => rightAverage μ i w f (x * i k))) := by
  let b (x : G) : C(K, ℂ) := ⟨fun k => f (x * i k), hf.comp (continuous_const.mul hi)⟩
  let T : C(K, ℂ) →ₗ[ℂ] (G → ℂ) := LinearMap.pi fun x => pairing μ (b x)
  have : FiniteDimensional ℂ (orbitSpan leftRegular w) := hw
  apply Submodule.finiteDimensional_of_le (S₂ := (orbitSpan leftRegular w).map T)
  apply Submodule.span_le.mpr
  rintro _ ⟨k, rfl⟩
  exact ⟨_, action_mem_orbitSpan leftRegular k w,
    funext fun x => (rightAverage_mul μ i w f x k).symm⟩

/-- Suppose a family of multipliers becomes independent of the noncompact factor in
a decomposition `x = b * i u`. Averaging its product with one compact-finite vector
against a fixed finite weight then gives a family of finite linear span. -/
theorem finite_rightAverage_mul (hi : Continuous i) (w : C(K, ℂ)) (hw : w ∈ finiteWeights)
    {f : G → ℂ} (hf : Continuous f)
    (hfK : FiniteDimensional ℂ (Submodule.span ℂ (Set.range fun k x => f (x * i k))))
    (A : Z → G → ℂ) (hA : ∀ z, Continuous (A z))
    (hdec : ∀ x : G, ∃ (b : G) (u : K), x = b * i u ∧ ∀ z k, A z (b * i k) = A z (i k)) :
    FiniteDimensional ℂ (Submodule.span ℂ (Set.range fun z =>
      rightAverage μ i w (fun x => A z x * f x))) := by
  choose b u hbu hb using hdec
  let F (x : G) : C(K, ℂ) := ⟨fun k => f (b x * i k), hf.comp (continuous_const.mul hi)⟩
  let a (z : Z) : C(K, ℂ) := ⟨fun k => A z (i k), (hA z).comp hi⟩
  let T : (G → ℂ) →ₗ[ℂ] (G → ℂ) := LinearMap.pi fun x => LinearMap.proj (b x)
  have hF : FiniteDimensional ℂ (Submodule.span ℂ (Set.range fun k x => F x k)) := by
    apply Submodule.finiteDimensional_of_le
      (S₂ := (Submodule.span ℂ (Set.range fun k x => f (x * i k))).map T)
    apply Submodule.span_le.mpr
    rintro _ ⟨k, rfl⟩
    exact ⟨_, Submodule.subset_span ⟨k, rfl⟩, rfl⟩
  have he : (fun z => rightAverage μ i w (fun x => A z x * f x)) =
      (fun z x => ∫ k, w k * (a z (u x * k) * F x (u x * k)) ∂μ) := by
    funext z x
    unfold rightAverage
    apply integral_congr_ae
    filter_upwards with k
    change w k * (A z (x * i k) * f (x * i k)) =
      w k * (A z (i (u x * k)) * f (b x * i (u x * k)))
    have hx : x * i k = b x * i (u x * k) := by
      rw [map_mul, ← mul_assoc, ← hbu]
    rw [hx, hb]
  rw [he]
  exact finite_average μ w hw F hF a u

end Langlands.Analysis.CompactHeightAverage
