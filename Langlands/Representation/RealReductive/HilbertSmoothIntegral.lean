import Langlands.Representation.RealReductive.HilbertSmoothTopology
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Analysis.LocallyConvex.WithSeminorms

/-!
# Integrals of continuous families of smooth vectors

For a unitary Hilbert representation `π` of a real reductive group, a continuous family
`γ : Z → HilbertSmooth R π` and a continuous compactly supported weight `b : Z → ℝ`, the
Hilbert-space integral `∫ b(z) γ(z) dμ(z)` is a smooth vector whose word derivatives are the
integrals of the word derivatives. A linear functional continuous on smooth vectors in the
sense of `IsContinuousOnSmoothVectorsFrechet` therefore commutes with such integrals.
-/

set_option autoImplicit false
noncomputable section
open Filter Function MeasureTheory _root_.Topology Set

namespace Langlands.RealReductive

universe u v b

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (R : RealReductiveGroup 𝔸 G) (π : HilbertRepresentation.{v,b} G)

local notation "𝔤" => R.lieAlgebra

namespace HilbertSmooth

local notation "V" => HilbertSmooth R π

theorem derivative_nil (x : V) : derivative R π [] x = (toSmooth R π x).val := rfl

theorem derivative_eq_iterated (w : List 𝔤) (x : V) :
    derivative R π w x = iteratedLieDerivativeFrechet R π.toFrechet w (toSmooth R π x).val :=
  coordinates_apply R π x w

theorem hasLieDerivativeFrechet_derivative (x : V) (w : List 𝔤) (X : 𝔤) :
    HasLieDerivativeFrechet R π.toFrechet X (derivative R π w x) (derivative R π (X :: w) x) :=
  (mem_range_coordinates R π (coordinates R π x)).mp ⟨x, rfl⟩ w X

omit [Group G] [TopologicalSpace G] [IsTopologicalGroup G] in
private theorem norm_action_of_isUnitary {H : Type v} [Group H] [TopologicalSpace H]
    (σ : HilbertRepresentation.{v,b} H) (hσ : σ.IsUnitary) (g : H) (y : σ.Space) :
    ‖σ.action g y‖ = ‖y‖ := by
  have e := hσ g y y
  rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at e
  have e' : ‖σ.action g y‖ ^ 2 = ‖y‖ ^ 2 := by exact_mod_cast e
  exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp e'

variable {Z : Type*} [TopologicalSpace Z] [MeasurableSpace Z] [OpensMeasurableSpace Z]
  [SecondCountableTopology Z] (μ : Measure Z) [IsFiniteMeasureOnCompacts μ]

/-- **Integrals of continuous families of smooth vectors are smooth**: for a unitary `π`, a
continuous `γ : Z → HilbertSmooth R π` and a continuous compactly supported `b : Z → ℝ`, some
smooth vector has, for every word `w`, the word derivative `∫ b(z) (d_w γ(z)) dμ(z)`. -/
theorem exists_integral (hπ : π.IsUnitary) {γ : Z → V} (hγ : Continuous γ) {b : Z → ℝ}
    (hb : Continuous b) (hbs : HasCompactSupport b) :
    ∃ u : V, ∀ w, derivative R π w u = ∫ z, b z • derivative R π w (γ z) ∂μ := by
  have hc : ∀ w, Continuous fun z => derivative R π w (γ z) := (continuous_iff R π).mp hγ
  have hint : ∀ w, Integrable (fun z => b z • derivative R π w (γ z)) μ := fun w =>
    (hb.smul (hc w)).integrable_of_hasCompactSupport hbs.smul_right
  set y : List 𝔤 → π.Space := fun w => ∫ z, b z • derivative R π w (γ z) ∂μ with hy
  have hmem : y ∈ Set.range (coordinates R π) := by
    refine (mem_range_coordinates R π y).mpr fun w X => ?_
    have hD := fun z => hasLieDerivativeFrechet_derivative R π (γ z) w X
    have key := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := μ) (x₀ := (0 : ℝ))
      (s := Set.univ)
      (F := fun (t : ℝ) (z : Z) => b z • π.action (R.exp (t • X)) (derivative R π w (γ z)))
      (F' := fun (t : ℝ) (z : Z) =>
        b z • π.action (R.exp (t • X)) (derivative R π (X :: w) (γ z)))
      (bound := fun z => ‖b z • derivative R π (X :: w) (γ z)‖) Filter.univ_mem
      (Eventually.of_forall fun t =>
        (hb.smul ((π.action _).continuous.comp (hc w))).aestronglyMeasurable)
      (by simpa only [zero_smul, R.exp_zero, map_one, one_apply_eq_self]
        using hint w)
      ((hb.smul ((π.action _).continuous.comp (hc (X :: w)))).aestronglyMeasurable)
      (Eventually.of_forall fun z t _ => by
        rw [norm_smul, norm_smul, norm_action_of_isUnitary π hπ])
      (hint (X :: w)).norm
      (Eventually.of_forall fun z t _ =>
        (hasDerivAt_action_exp_smul π (hD z) t).const_smul (b z))
    have he : ∀ t : ℝ, (∫ z, b z • π.action (R.exp (t • X)) (derivative R π w (γ z)) ∂μ) =
        π.action (R.exp (t • X)) (y w) := fun t => by
      rw [hy, ← (π.action (R.exp (t • X))).integral_comp_comm (hint w)]
      congr 1
      funext z
      exact ((π.action (R.exp (t • X))).map_smul_of_tower (b z) _).symm
    have h0 : (∫ z, b z • π.action (R.exp ((0 : ℝ) • X)) (derivative R π (X :: w) (γ z)) ∂μ) =
        y (X :: w) := by
      simp only [zero_smul, R.exp_zero, map_one, one_apply_eq_self, hy]
    have hd : HasDerivAt (fun t : ℝ => π.action (R.exp (t • X)) (y w)) (y (X :: w)) 0 := by
      have := key.2
      rw [h0] at this
      simpa only [he] using this
    refine (hasDerivAt_iff_tendsto_slope.mp hd).congr' (Eventually.of_forall fun t => ?_)
    change slope (fun s : ℝ => π.action (R.exp (s • X)) (y w)) 0 t =
      t⁻¹ • (π.action (R.exp (t • X)) (y w) - y w)
    rw [slope_def_module, sub_zero, zero_smul, R.exp_zero, map_one,
      one_apply_eq_self]
  obtain ⟨u, hu⟩ := hmem
  exact ⟨u, fun w => congrFun hu w⟩

/-- A linear functional continuous on smooth vectors factors, on smooth vectors, through a
continuous linear functional of finitely many word derivatives. -/
theorem exists_factor (ω : Module.Dual ℂ π.Space)
    (hω : IsContinuousOnSmoothVectorsFrechet R π.toFrechet
      (ω.comp (smoothVectorsFrechet R π.toFrechet).subtype)) :
    ∃ (T : Finset (List 𝔤)) (g : StrongDual ℂ (T → π.Space)),
      ∀ x : V, ω (derivative R π [] x) = g (fun w => derivative R π w.1 x) := by
  obtain ⟨p, hp, T, C, hb⟩ := hω
  obtain ⟨Cp, -, hpb⟩ := Seminorm.bound_of_continuous_normedSpace (F := π.Space) p (by exact hp)
  let Φ : V →ₗ[ℂ] (T → π.Space) := LinearMap.pi fun w => (derivative R π w.1).toLinearMap
  let ω' : V →ₗ[ℂ] ℂ := ω ∘ₗ (derivative R π []).toLinearMap
  set K : ℝ := max C 0 * (T.card * max Cp 0) with hK
  have hbound : ∀ x : V, ‖ω' x‖ ≤ K * ‖Φ x‖ := by
    intro x
    have h1 := hb (toSmooth R π x)
    have h2 : ∑ Xs ∈ T, p (iteratedLieDerivativeFrechet R π.toFrechet Xs (toSmooth R π x).val)
        ≤ T.card * max Cp 0 * ‖Φ x‖ := by
      calc ∑ Xs ∈ T, p (iteratedLieDerivativeFrechet R π.toFrechet Xs (toSmooth R π x).val)
          ≤ ∑ _Xs ∈ T, max Cp 0 * ‖Φ x‖ := by
            refine Finset.sum_le_sum fun Xs hXs => ?_
            rw [← derivative_eq_iterated]
            refine (hpb _).trans ?_
            have hn : ‖derivative R π Xs x‖ ≤ ‖Φ x‖ :=
              norm_le_pi_norm (Φ x) ⟨Xs, hXs⟩
            exact mul_le_mul (le_max_left _ _) hn (norm_nonneg _) (le_max_right _ _)
        _ = T.card * max Cp 0 * ‖Φ x‖ := by
            rw [Finset.sum_const, nsmul_eq_mul, mul_assoc]
    have hs0 : 0 ≤ ∑ Xs ∈ T,
        p (iteratedLieDerivativeFrechet R π.toFrechet Xs (toSmooth R π x).val) :=
      Finset.sum_nonneg fun _ _ => apply_nonneg _ _
    calc ‖ω' x‖ = ‖(ω.comp (smoothVectorsFrechet R π.toFrechet).subtype)
          (toSmooth R π x)‖ := rfl
      _ ≤ C * ∑ Xs ∈ T,
          p (iteratedLieDerivativeFrechet R π.toFrechet Xs (toSmooth R π x).val) := h1
      _ ≤ max C 0 * ∑ Xs ∈ T,
          p (iteratedLieDerivativeFrechet R π.toFrechet Xs (toSmooth R π x).val) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) hs0
      _ ≤ max C 0 * (T.card * max Cp 0 * ‖Φ x‖) :=
          mul_le_mul_of_nonneg_left h2 (le_max_right _ _)
      _ = K * ‖Φ x‖ := by rw [hK]; ring
  have hker : LinearMap.ker Φ ≤ LinearMap.ker ω' := by
    intro x hx
    rw [LinearMap.mem_ker] at hx ⊢
    have := hbound x
    rw [hx, norm_zero, mul_zero] at this
    exact norm_le_zero_iff.mp this
  let f₂ : LinearMap.range Φ →ₗ[ℂ] ℂ :=
    ((LinearMap.ker Φ).liftQ ω' hker).comp Φ.quotKerEquivRange.symm.toLinearMap
  have hf₂ : ∀ x : V, f₂ ⟨Φ x, LinearMap.mem_range_self Φ x⟩ = ω' x := by
    intro x
    simp only [f₂, LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply,
      LinearMap.quotKerEquivRange_symm_apply_image, Submodule.mkQ_apply,
      Submodule.liftQ_apply]
  have hf₂b : ∀ y, ‖f₂ y‖ ≤ K * ‖y‖ := by
    rintro ⟨_, x, rfl⟩
    rw [hf₂]
    exact hbound x
  obtain ⟨g, hg, -⟩ := exists_extension_norm_eq (LinearMap.range Φ) (f₂.mkContinuous K hf₂b)
  refine ⟨T, g, fun x => ?_⟩
  have := hg ⟨Φ x, LinearMap.mem_range_self Φ x⟩
  rw [LinearMap.mkContinuous_apply, hf₂] at this
  exact this.symm

/-- **A functional continuous on smooth vectors commutes with integrals of continuous families
of smooth vectors** against continuous compactly supported weights, for unitary `π`. -/
theorem integral_comm (hπ : π.IsUnitary) (ω : Module.Dual ℂ π.Space)
    (hω : IsContinuousOnSmoothVectorsFrechet R π.toFrechet
      (ω.comp (smoothVectorsFrechet R π.toFrechet).subtype))
    {γ : Z → V} (hγ : Continuous γ) {b : Z → ℝ} (hb : Continuous b) (hbs : HasCompactSupport b) :
    ω (∫ z, b z • derivative R π [] (γ z) ∂μ) = ∫ z, b z • ω (derivative R π [] (γ z)) ∂μ := by
  obtain ⟨u, hu⟩ := exists_integral R π μ hπ hγ hb hbs
  obtain ⟨T, g, hg⟩ := exists_factor R π ω hω
  have hc : ∀ w, Continuous fun z => derivative R π w (γ z) := (continuous_iff R π).mp hγ
  have hint : ∀ w, Integrable (fun z => b z • derivative R π w (γ z)) μ := fun w =>
    (hb.smul (hc w)).integrable_of_hasCompactSupport hbs.smul_right
  have hΦc : Continuous fun z => (fun w : T => derivative R π w.1 (γ z)) :=
    continuous_pi fun w => hc w.1
  have hΦi : Integrable (fun z => b z • (fun w : T => derivative R π w.1 (γ z))) μ :=
    (hb.smul hΦc).integrable_of_hasCompactSupport hbs.smul_right
  have hpi : (fun w : T => derivative R π w.1 u) =
      ∫ z, b z • (fun w : T => derivative R π w.1 (γ z)) ∂μ := by
    funext w
    rw [hu]
    exact (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : T => π.Space) w).integral_comp_comm
      hΦi
  rw [← hu [], hg, hpi, ← g.integral_comp_comm hΦi]
  congr 1
  funext z
  rw [g.map_smul_of_tower, hg]
