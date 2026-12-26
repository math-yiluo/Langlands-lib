import Langlands.Stabilization.Local.CentralAverage

/-! # Convergence and descent of the central integral -/

noncomputable section
open Classical MeasureTheory
open scoped ENNReal

namespace Langlands.Stabilization.Local.CentralAverage
open StableSystem

universe u v w r t

variable {Z : Type u} [CommGroup Z] [TopologicalSpace Z] [IsTopologicalGroup Z]
    [MeasurableSpace Z] [BorelSpace Z]
    {Γ : Type v} [MulAction Z Γ] {X : Type w} [AddCommGroup X] [Module ℂ X]
    {Λ : Type r} {H : Γ → Λ} {cut : Λ → Module.End ℂ X} {T : X →ₗ[ℂ] (Γ → ℂ)}
    (μ : Measure Z) [μ.IsHaarMeasure] (χ : Z →* ℂˣ)

private theorem converges (h : HeightControl H cut T Z) (hχ : Continuous (fun z => (χ z : ℂ)))
    (x : X) (γ : Γ) : HasCompactSupport (fun z : Z => T x (z • γ)) ∧
      Integrable (integrand χ T x γ) μ := by
  have hc : HasCompactSupport (fun z : Z => T x (z • γ)) := by
    refine HasCompactSupport.of_support_subset_isCompact ((h.finite x).isCompact_biUnion
      (f := fun a => {z : Z | H (z • γ) = a}) (fun a _ => h.compact γ a)) ?_
    intro z hz
    refine Set.mem_iUnion₂.mpr ⟨H (z • γ), ?_, rfl⟩
    change cut (H (z • γ)) x ≠ 0
    intro he
    apply hz
    change T x (z • γ) = 0
    rw [h.slice x (z • γ), he, map_zero, Pi.zero_apply]
  refine ⟨hc, ((h.continuous x γ).mul hχ).integrable_of_hasCompactSupport ?_⟩
  exact hc.mul_right (f' := fun z => (χ z : ℂ))

private def avgMap (hi : ∀ x γ, Integrable (integrand χ T x γ) μ) : X →ₗ[ℂ] (Γ → ℂ) where
  toFun := average μ χ T
  map_add' x y := by
    funext γ
    have h : integrand χ T (x + y) γ = integrand χ T x γ + integrand χ T y γ := by
      funext z
      simp only [integrand, map_add, Pi.add_apply, add_mul]
    unfold average
    rw [h]
    exact integral_add (hi x γ) (hi y γ)
  map_smul' c x := by
    funext γ
    simp only [average, integrand, map_smul, Pi.smul_apply, smul_eq_mul,
      RingHom.id_apply, mul_assoc, integral_const_mul]

private theorem avg_translate (z : Z) (x : X) (γ : Γ) :
    average μ χ T x (z • γ) = (χ z : ℂ)⁻¹ * average μ χ T x γ := by
  unfold average
  rw [← integral_mul_left_eq_self (μ := μ) (integrand χ T x γ) z, ← integral_const_mul]
  congr 1
  funext u
  simp only [integrand, mul_smul, smul_comm u z γ, map_mul, Units.val_mul]
  have hn : (χ z : ℂ) ≠ 0 := Units.ne_zero _
  field_simp

theorem centralAverage : CentralAverageStatement.{u,v,w,r,t} := by
  intro Z _ _ _ _ _ _ _ Γ _ X _ _ Λ H cut T h μ _ χ hχ
  have hi := converges μ χ h hχ
  refine ⟨hi, ?_⟩
  intro Y _ _ P τ hP ht
  let g := avgMap (T := T) μ χ (fun x γ => (hi x γ).2)
  have hk : LinearMap.ker P ≤ LinearMap.ker g := by
    refine hP.2.trans (iSup_le fun z => ?_)
    rintro _ ⟨x, rfl⟩
    rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply,
      map_sub, map_smul, sub_eq_zero]
    funext γ
    change average μ χ T (τ z x) γ = (χ z : ℂ) * average μ χ T x γ
    have e : average μ χ T (τ z x) γ = average μ χ T x (z⁻¹ • γ) := by
      simp only [average, integrand, ht, smul_comm z⁻¹]
    rw [e, avg_translate, map_inv, Units.val_inv_eq_inv_val, inv_inv]
  let F := (LinearMap.liftOfSurjective hP.1) ⟨g, hk⟩
  have he : ∀ x, F (P x) = average μ χ T x := fun _ => LinearMap.equivOfSurjective_apply hP.1 hk
  refine ⟨F, ⟨he, ?_, ?_⟩, ?_⟩
  · intro y z γ
    obtain ⟨x, rfl⟩ := hP.1 y
    rw [he, avg_translate]
  · intro c x
    rw [map_smul, he]
    funext γ
    simp only [average, integral_smul_measure, Pi.smul_apply, smul_eq_mul, Complex.real_smul]
  · intro F' hF'
    apply LinearMap.ext
    intro y
    obtain ⟨x, rfl⟩ := hP.1 y
    exact (hF'.1 x).trans (he x).symm

end Langlands.Stabilization.Local.CentralAverage
