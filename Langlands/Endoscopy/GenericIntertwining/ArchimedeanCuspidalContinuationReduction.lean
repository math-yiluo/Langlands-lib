import Langlands.Endoscopy.GenericIntertwining.ArchimedeanCuspidalJacquetDescentStatement
import Langlands.Endoscopy.GenericIntertwining.ArchimedeanMinimalInduction
import Langlands.Endoscopy.GenericIntertwining.ArchimedeanEvaluation

/-! # Jacquet continuation for discrete series inducing data from minimal principal series -/

noncomputable section

namespace Langlands.Endoscopy.GenericIntertwining.SmoothModel

open Langlands.RealReductive MeasureTheory Filter _root_.Topology _root_.InnerProductSpace

universe u v b


section Linear

variable {M N : Type*} [AddCommGroup M] [Module ℂ M] [AddCommGroup N] [Module ℂ N]

/-- A linear form vanishing on the kernel of a surjection, read on the target. -/
def descendForm (T : M →ₗ[ℂ] N) (hT : Function.Surjective T) (ℓ : Module.Dual ℂ M)
    (hℓ : ∀ F, T F = 0 → ℓ F = 0) : Module.Dual ℂ N :=
  ((LinearMap.ker T).liftQ ℓ fun F hF => hℓ F hF).comp
    (T.quotKerEquivOfSurjective hT).symm.toLinearMap

theorem descendForm_apply (T : M →ₗ[ℂ] N) (hT : Function.Surjective T) (ℓ : Module.Dual ℂ M)
    (hℓ : ∀ F, T F = 0 → ℓ F = 0) (F : M) : descendForm T hT ℓ hℓ (T F) = ℓ F := by
  have h : (T.quotKerEquivOfSurjective hT).symm (T F) = Submodule.Quotient.mk F := by
    rw [LinearEquiv.symm_apply_eq]
    rfl
  simp only [descendForm, LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply, h]
  rfl

/-- Difference of two continuous linear forms for an explicitly given topology. -/
theorem continuous_sub_forms (t : TopologicalSpace M) {f g : Module.Dual ℂ M}
    (hf : Continuous[t, inferInstance] f) (hg : Continuous[t, inferInstance] g) :
    Continuous[t, inferInstance] (f - g : Module.Dual ℂ M) := by
  let := t
  exact hf.sub hg

/-- Composition of continuous maps for explicitly given topologies. -/
theorem continuous_comp_explicit {X Y Z : Type*} (tX : TopologicalSpace X)
    (tY : TopologicalSpace Y) (tZ : TopologicalSpace Z) {f : Y → Z} {g : X → Y}
    (hf : Continuous[tY, tZ] f) (hg : Continuous[tX, tY] g) : Continuous[tX, tZ] (f ∘ g) := by
  let := tX
  let := tY
  let := tZ
  exact hf.comp hg

end Linear

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G} {P : ParabolicPair R}
  {σ : HilbertRepresentation.{v,b} P.zeroLeviSubgroup}

/-- An irreducible unitary representation of the compact zero Levi of a
minimal pair is finite dimensional. -/
theorem finiteDimensional_of_minimal (hP : P.IsMinimal) (hu : σ.IsUnitary)
    (hi : σ.IsIrreducible) : FiniteDimensional ℂ σ.Space := by
  let := P.compactSpace_zeroLeviSubgroup hP
  let := P.zeroLevi.t2Space
  let : MeasurableSpace P.zeroLeviSubgroup := borel _
  let : BorelSpace P.zeroLeviSubgroup := ⟨rfl⟩
  exact Langlands.Archimedean.finiteDimensional_of_compact_unitary_irreducible σ.action
    Measure.haar σ.continuous_action (fun g x => by
      rw [norm_eq_sqrt_re_inner (𝕜 := ℂ), hu g x x, ← norm_eq_sqrt_re_inner (𝕜 := ℂ)]) hi

variable [MeasurableSpace G] {U : Subgroup G} {χ : U →* ℂˣ} {c : JacquetCell U}

theorem hasCompactSupport_flatTransport {x y : P.ComplexDual} (F : P.normalizedInductionSmooth σ x)
    (hF : HasCompactSupport (fun n : c.domain => F.val (n.val⁻¹ * c.long))) :
    HasCompactSupport (fun n : c.domain => (flatTransport σ x y F).val (n.val⁻¹ * c.long)) := by
  simp only [flatTransport_apply]
  exact hF.smul_left

theorem integrable_integrand_of_compact [BorelSpace G] (hχ : Continuous fun n : U => (χ n : ℂ))
    {ω : Module.Dual ℂ σ.Space} (hω : Continuous ω) {x : P.ComplexDual}
    (F : P.normalizedInductionSmooth σ x)
    (hF : HasCompactSupport (fun n : c.domain => F.val (n.val⁻¹ * c.long))) :
    Integrable (integrand c χ ω F) c.μ := by
  have := c.haar
  have hc : Continuous (integrand c χ ω F) := by
    unfold integrand
    refine (hω.comp ((ParabolicPair.continuous_of_mem_normalizedInductionSmooth
      F.property).comp ?_)).mul ?_
    · exact (continuous_subtype_val.inv).mul continuous_const
    · exact (hχ.comp (continuous_subtype_val.subtype_mk _)).inv₀ (fun n => Units.ne_zero _)
  refine hc.integrable_of_hasCompactSupport ?_
  unfold integrand
  exact (hF.comp_left (map_zero ω)).mul_right

/-- An entire family with finite dimensional inducing data is given by the
Jacquet integral at every exponent on sections with compact open-cell slice. -/
theorem EntireJacquet.integral_of_compactSlice [BorelSpace G] [FiniteDimensional ℂ σ.Space]
    (hχ : Continuous fun n : U => (χ n : ℂ)) {ω : Module.Dual ℂ σ.Space}
    {Ω : ∀ x, Whittaker.functionals U χ (Ind P σ x)} (h : EntireJacquet c χ σ ω Ω)
    (x : P.ComplexDual) (F : P.normalizedInductionSmooth σ x)
    (hF : HasCompactSupport (fun n : c.domain => F.val (n.val⁻¹ * c.long))) :
    (∫ n, integrand c χ ω F n ∂c.μ) = (Ω x).val F := by
  obtain ⟨t, ht⟩ := h.chamber
  obtain ⟨y, hy⟩ := P.nonempty_positiveConeTranslate t
  have hp : ParameterLine (fun z : ℂ => x + z • (y - x)) := ⟨x, y - x, rfl⟩
  let f : ∀ z : ℂ, P.normalizedInductionSmooth σ (x + z • (y - x)) := fun z =>
    flatTransport σ x (x + z • (y - x)) F
  have hf : Flat σ (fun z : ℂ => x + z • (y - x)) f := fun z k hk =>
    (flatTransport_compact σ x _ F ⟨k, hk⟩).trans (flatTransport_compact σ x _ F ⟨k, hk⟩).symm
  have hω : Continuous ω := ω.continuous_of_finiteDimensional
  have ha₁ : AnalyticOnNhd ℂ (fun z => ∫ n, integrand c χ ω (f z) n ∂c.μ) Set.univ :=
    hf.analytic_jacquet isOpen_univ (fun z _ =>
      integrable_integrand_of_compact hχ hω _ (hasCompactSupport_flatTransport F hF))
  have ha₂ : AnalyticOnNhd ℂ (fun z => (Ω (x + z • (y - x))).val (f z)) Set.univ :=
    h.analytic _ hp f hf
  have hp1 : x + (1 : ℂ) • (y - x) ∈ P.positiveConeTranslate t := by
    simpa only [one_smul, add_sub_cancel] using hy
  have hev : (fun z => ∫ n, integrand c χ ω (f z) n ∂c.μ) =ᶠ[𝓝 1]
      (fun z => (Ω (x + z • (y - x))).val (f z)) := by
    have ho : IsOpen ((fun z : ℂ => x + z • (y - x)) ⁻¹' P.positiveConeTranslate t) :=
      (P.isOpen_positiveConeTranslate t).preimage hp.continuous
    filter_upwards [ho.mem_nhds hp1] with z hz
    exact (ht _ hz (f z)).2
  have heq := ha₁.eqOn_of_preconnected_of_eventuallyEq ha₂ isPreconnected_univ
    (Set.mem_univ 1) hev (Set.mem_univ 0)
  have key : ∀ w : P.ComplexDual, w = x →
      (∫ n, integrand c χ ω (flatTransport σ x w F) n ∂c.μ) =
        (Ω w).val (flatTransport σ x w F) →
      (∫ n, integrand c χ ω F n ∂c.μ) = (Ω x).val F := by
    rintro w rfl hw
    simpa only [flatTransport_self] using hw
  exact key _ (by rw [zero_smul, add_zero]) heq

/-- An absolutely convergent Jacquet integral that is a Whittaker functional is
continuous for the smooth topology. -/
theorem continuous_of_integral (hσ : σ.IsUnitary) {ω : Module.Dual ℂ σ.Space}
    (hω : SmoothWhittaker c χ σ ω) {x : P.ComplexDual} (J : Whittaker.functionals U χ (Ind P σ x))
    (hJ : ∀ F : P.normalizedInductionSmooth σ x,
      Integrable (integrand c χ ω F) c.μ ∧ (∫ n, integrand c χ ω F n ∂c.μ) = J.val F) :
    Continuous[P.smoothInductionTopology σ x, inferInstance] J.val := by
  have hc : Continues c χ σ (fun _ => x) ω (fun _ => J) Set.univ Set.univ :=
    { zero := Set.mem_univ 0
      connected := isPreconnected_univ
      openSet := isOpen_univ
      region := subset_rfl
      openRegion := isOpen_univ
      nonempty := Set.univ_nonempty
      integral := fun _ _ F => hJ F
      analytic := fun f hf => by
        have he : (fun z => J.val (f z)) = fun _ => J.val (f 0) := funext fun z => by
          rw [ext_compact σ x (fun k => hf z k k.property)]
        rw [he]
        exact analyticOnNhd_const }
  exact hc.continuous_of_one hσ (hω.continuous_eval x)

/-- The absolutely convergent Jacquet integral as a Whittaker functional. -/
def integralFunctional [BorelSpace G] (hW : JacquetIntegralWhittaker.{u,v,b})
    {B : ParabolicPair R} (hc : GenericCell B P c χ) {ω : Module.Dual ℂ σ.Space}
    (hω : SmoothWhittaker c χ σ ω) (x : P.ComplexDual)
    (hi : ∀ F : P.normalizedInductionSmooth σ x, Integrable (integrand c χ ω F) c.μ) :
    Whittaker.functionals U χ (Ind P σ x) :=
  ⟨{ toFun := fun F => ∫ n, integrand c χ ω F n ∂c.μ
     map_add' := fun F F' => by
       rw [← integral_add (hi F) (hi F')]
       congr 1
       funext n
       simp only [integrand, Submodule.coe_add, Pi.add_apply, map_add, add_mul]
     map_smul' := fun a F => by
       rw [RingHom.id_apply, smul_eq_mul, ← integral_const_mul]
       congr 1
       funext n
       simp only [integrand, Submodule.coe_smul_of_tower, Pi.smul_apply, map_smul, smul_eq_mul,
         mul_assoc] },
   fun u F => hW B P c χ σ ω x hc hω hi u F⟩

theorem integralFunctional_apply [BorelSpace G] (hW : JacquetIntegralWhittaker.{u,v,b})
    {B : ParabolicPair R} (hc : GenericCell B P c χ) {ω : Module.Dual ℂ σ.Space}
    (hω : SmoothWhittaker c χ σ ω) (x : P.ComplexDual)
    (hi : ∀ F : P.normalizedInductionSmooth σ x, Integrable (integrand c χ ω F) c.μ)
    (F : P.normalizedInductionSmooth σ x) :
    (integralFunctional hW hc hω x hi).val F = ∫ n, integrand c χ ω F n ∂c.μ :=
  rfl

/-- The Jacquet integral of a section whose open-cell slice is `φ • v`. -/
theorem integral_slice {x : P.ComplexDual} (φ : c.domain → ℂ)
    (hφ : (∫ n, φ n * (χ (Subgroup.inclusion c.le n) : ℂ)⁻¹ ∂c.μ) = 1)
    (μ : Module.Dual ℂ σ.Space) (v : σ.Space) (F : P.normalizedInductionSmooth σ x)
    (hF : ∀ n : c.domain, F.val (n.val⁻¹ * c.long) = φ n • v) :
    (∫ n, integrand c χ μ F n ∂c.μ) = μ v := by
  have he : integrand c χ μ F = fun n => μ v * (φ n * (χ (Subgroup.inclusion c.le n) : ℂ)⁻¹) := by
    funext n
    simp only [integrand, hF n, map_smul, smul_eq_mul]
    ring
  rw [he, integral_const_mul, hφ, mul_one]

section Descent

variable {P₀ : ParabolicPair R} {δ : HilbertRepresentation.{v,b} P₀.zeroLeviSubgroup}
  {ξ : P₀.ComplexDual} {ι : P.ComplexDual →ₗ[ℂ] P₀.ComplexDual}
  {T : ∀ x : P.ComplexDual,
    P₀.normalizedInductionSmooth δ (ξ + ι x) →ₗ[ℂ] P.normalizedInductionSmooth σ x}

omit [MeasurableSpace G] in
theorem parameterLine_comp {p : ℂ → P.ComplexDual} (hp : ParameterLine p) :
    ParameterLine (fun z => ξ + ι (p z)) := by
  obtain ⟨a, d, rfl⟩ := hp
  exact ⟨ξ + ι a, ι d, funext fun z => by simp only [map_add, map_smul, add_assoc]⟩

omit [MeasurableSpace G] in
/-- A family vanishing on the kernels in the chamber vanishes on every kernel. -/
theorem stages_kernel
    (hK : ∀ x x' (F : P₀.normalizedInductionSmooth δ (ξ + ι x))
      (F' : P₀.normalizedInductionSmooth δ (ξ + ι x')),
      (∀ k ∈ R.maximalCompact, F.val k = F'.val k) →
        ∀ k ∈ R.maximalCompact, (T x F).val k = (T x' F').val k)
    {Ω₀ : ∀ η, Whittaker.functionals U χ (Ind P₀ δ η)}
    (hΩ₀ : ∀ p : ℂ → P₀.ComplexDual, ParameterLine p →
      ∀ f : ∀ z, P₀.normalizedInductionSmooth δ (p z), Flat δ p f →
        AnalyticOnNhd ℂ (fun z => (Ω₀ (p z)).val (f z)) Set.univ) (t : ℝ)
    (hcone : ∀ x ∈ P.positiveConeTranslate t, ∀ F, T x F = 0 → (Ω₀ (ξ + ι x)).val F = 0)
    (x : P.ComplexDual) (F : P₀.normalizedInductionSmooth δ (ξ + ι x)) (hF : T x F = 0) :
    (Ω₀ (ξ + ι x)).val F = 0 := by
  obtain ⟨y, hy⟩ := P.nonempty_positiveConeTranslate t
  have hp : ParameterLine (fun z : ℂ => x + z • (y - x)) := ⟨x, y - x, rfl⟩
  let h : ∀ z : ℂ, P₀.normalizedInductionSmooth δ (ξ + ι (x + z • (y - x))) := fun z =>
    flatTransport δ (ξ + ι x) _ F
  have hh : Flat δ (fun z : ℂ => ξ + ι (x + z • (y - x))) h := fun z k hk =>
    (flatTransport_compact δ _ _ F ⟨k, hk⟩).trans (flatTransport_compact δ _ _ F ⟨k, hk⟩).symm
  have hz : ∀ z, T (x + z • (y - x)) (h z) = 0 := fun z =>
    ext_compact σ _ fun k => by
      rw [hK _ x (h z) F (fun k hk => flatTransport_compact δ _ _ F ⟨k, hk⟩) k k.property, hF]
      rfl
  have ha := hΩ₀ _ (parameterLine_comp hp) h hh
  have hp1 : x + (1 : ℂ) • (y - x) ∈ P.positiveConeTranslate t := by
    simpa only [one_smul, add_sub_cancel] using hy
  have hev : (fun z => (Ω₀ (ξ + ι (x + z • (y - x)))).val (h z)) =ᶠ[𝓝 1] 0 := by
    have ho : IsOpen ((fun z : ℂ => x + z • (y - x)) ⁻¹' P.positiveConeTranslate t) :=
      (P.isOpen_positiveConeTranslate t).preimage hp.continuous
    filter_upwards [ho.mem_nhds hp1] with z hzc
    exact hcone _ hzc (h z) (hz z)
  have h0 := ha.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ
    (Set.mem_univ 1) hev (Set.mem_univ 0)
  have key : ∀ w : P.ComplexDual, w = x →
      (Ω₀ (ξ + ι w)).val (flatTransport δ (ξ + ι x) (ξ + ι w) F) = 0 →
        (Ω₀ (ξ + ι x)).val F = 0 := by
    rintro w rfl hw
    simpa only [flatTransport_self] using hw
  exact key _ (by rw [zero_smul, add_zero]) h0

omit [MeasurableSpace G] in
/-- A family read through the surjections inherits weak holomorphy. -/
theorem stages_analytic
    (hK : ∀ x x' (F : P₀.normalizedInductionSmooth δ (ξ + ι x))
      (F' : P₀.normalizedInductionSmooth δ (ξ + ι x')),
      (∀ k ∈ R.maximalCompact, F.val k = F'.val k) →
        ∀ k ∈ R.maximalCompact, (T x F).val k = (T x' F').val k)
    (hS : ∀ x, Function.Surjective (T x))
    {Ω₀ : ∀ η, Whittaker.functionals U χ (Ind P₀ δ η)}
    (hΩ₀ : ∀ p : ℂ → P₀.ComplexDual, ParameterLine p →
      ∀ f : ∀ z, P₀.normalizedInductionSmooth δ (p z), Flat δ p f →
        AnalyticOnNhd ℂ (fun z => (Ω₀ (p z)).val (f z)) Set.univ)
    (Ω : ∀ x, Whittaker.functionals U χ (Ind P σ x))
    (hΩ : ∀ x F, (Ω x).val (T x F) = (Ω₀ (ξ + ι x)).val F)
    (p : ℂ → P.ComplexDual) (hp : ParameterLine p)
    (f : ∀ z, P.normalizedInductionSmooth σ (p z)) (hf : Flat σ p f) :
    AnalyticOnNhd ℂ (fun z => (Ω (p z)).val (f z)) Set.univ := by
  obtain ⟨F₀, hF₀⟩ := hS (p 0) (f 0)
  let h : ∀ z, P₀.normalizedInductionSmooth δ (ξ + ι (p z)) := fun z =>
    flatTransport δ (ξ + ι (p 0)) _ F₀
  have hh : Flat δ (fun z => ξ + ι (p z)) h := fun z k hk =>
    (flatTransport_compact δ _ _ F₀ ⟨k, hk⟩).trans (flatTransport_compact δ _ _ F₀ ⟨k, hk⟩).symm
  have he : ∀ z, T (p z) (h z) = f z := fun z => ext_compact σ _ fun k => by
    rw [hK _ (p 0) (h z) F₀ (fun k hk => flatTransport_compact δ _ _ F₀ ⟨k, hk⟩) k k.property,
      hF₀]
    exact (hf z k k.property).symm
  have hfun : (fun z => (Ω (p z)).val (f z)) = fun z => (Ω₀ (ξ + ι (p z))).val (h z) :=
    funext fun z => by rw [← he z, hΩ]
  rw [hfun]
  exact hΩ₀ _ (parameterLine_comp hp) h hh

/-- Pull the chamber integrals back along one `U`-intertwiner whose values
on the Jacquet slice depend only on the source slice. This pullback agrees
with a single continued minimal Jacquet integral along the affine parameter map. -/
theorem stages_component [BorelSpace G]
    (h₁ : MinimalJacquetContinuation.{u,v,b}) (h₂ : MinimalWhittakerBruhat.{u,v,b})
    (h₃ : OpenCellJacquetSections.{u,v,b})
    {B : ParabolicPair R} {c₀ : JacquetCell U} {ω : Module.Dual ℂ σ.Space}
    (hc₀ : GenericCell B P₀ c₀ χ) (hP₀ : P₀.IsMinimal) (hδ : δ.IsUnitary)
    (hδi : δ.IsIrreducible)
    (hTi : ∀ x (a : U) (F : P₀.normalizedInductionSmooth δ (ξ + ι x)),
      T x (Ind P₀ δ (ξ + ι x) a F) = Ind P σ x a (T x F))
    (hTc : ∀ x, Continuous[P₀.smoothInductionTopology δ (ξ + ι x),
      P.smoothInductionTopology σ x] (T x))
    (hTN : ∀ x x' (F : P₀.normalizedInductionSmooth δ (ξ + ι x))
      (F' : P₀.normalizedInductionSmooth δ (ξ + ι x')),
      (∀ n : c₀.domain, F.val (n.val⁻¹ * c₀.long) = F'.val (n.val⁻¹ * c₀.long)) →
        ∀ n : c.domain, (T x F).val (n.val⁻¹ * c.long) = (T x' F').val (n.val⁻¹ * c.long))
    {t₀ : ℝ} {J : ∀ x ∈ P.positiveConeTranslate t₀, Whittaker.functionals U χ (Ind P σ x)}
    (hJ : ∀ x hx F, (J x hx).val F = ∫ n, integrand c χ ω F n ∂c.μ)
    (hJc : ∀ x hx, Continuous[P.smoothInductionTopology σ x, inferInstance] (J x hx).val) :
    ∃ (μ : Module.Dual ℂ δ.Space) (Ω₀ : ∀ η, Whittaker.functionals U χ (Ind P₀ δ η)),
      EntireJacquet c₀ χ δ μ Ω₀ ∧
      ∀ x hx F, (J x hx).val (T x F) = (Ω₀ (ξ + ι x)).val F := by
  have hfd : FiniteDimensional ℂ δ.Space := finiteDimensional_of_minimal hP₀ hδ hδi
  let Λ : ∀ x ∈ P.positiveConeTranslate t₀, Whittaker.functionals U χ (Ind P₀ δ (ξ + ι x)) :=
    fun x hx => ⟨(J x hx).val ∘ₗ T x, fun u F => by
      change (J x hx).val (T x (Ind P₀ δ (ξ + ι x) u F)) = _
      rw [hTi]
      exact (J x hx).property u (T x F)⟩
  have hΛ : ∀ x hx F, (Λ x hx).val F = (J x hx).val (T x F) := fun _ _ _ => rfl
  have hΛc : ∀ x hx,
      Continuous[P₀.smoothInductionTopology δ (ξ + ι x), inferInstance] (Λ x hx).val :=
    fun x hx => by
      have h := continuous_comp_explicit _ _ _ (hJc x hx) (hTc x)
      exact h
  have hΛzero : ∀ x hx (F : P₀.normalizedInductionSmooth δ (ξ + ι x)),
      (∀ n : c₀.domain, F.val (n.val⁻¹ * c₀.long) = 0) →
      (Λ x hx).val F = 0 := by
    intro x hx F hF
    have hz := hTN x x F 0 (fun n => hF n)
    rw [hΛ, hJ]
    simp only [integrand, hz, map_zero, Submodule.coe_zero, Pi.zero_apply, zero_mul, integral_zero]
  have hB := fun x hx =>
    h₂ B P₀ c₀ χ δ (ξ + ι x) (Λ x hx) hc₀ hP₀ hδ hδi (hΛc x hx) (hΛzero x hx)
  choose μx hμx using fun x hx => (hB x hx).1
  obtain ⟨φ, -, hφs, hφ, hsec⟩ := h₃ B P₀ c₀ χ δ hc₀
  obtain ⟨x₁, hx₁⟩ := P.nonempty_positiveConeTranslate t₀
  have hslice : ∀ x hx, ∀ v ∈ smoothVectorsFrechet P₀.zeroLevi δ.toFrechet,
      ∃ F : P₀.normalizedInductionSmooth δ (ξ + ι x),
        (∀ n : c₀.domain, F.val (n.val⁻¹ * c₀.long) = φ n • v) ∧
          μx x hx v = ∫ n, integrand c χ ω (T x F) n ∂c.μ := by
    intro x hx v hv
    obtain ⟨F, hF⟩ := hsec (ξ + ι x) v hv
    have hcs : HasCompactSupport (fun n : c₀.domain => F.val (n.val⁻¹ * c₀.long)) := by
      simp only [hF]
      exact hφs.smul_right
    refine ⟨F, hF, ?_⟩
    rw [← integral_slice φ hφ (μx x hx) v F hF, (hμx x hx F hcs).2, hΛ x hx, hJ x hx]
  have hind : ∀ x hx, ∀ v ∈ smoothVectorsFrechet P₀.zeroLevi δ.toFrechet,
      μx x hx v = μx x₁ hx₁ v := by
    intro x hx v hv
    obtain ⟨F, hF, e⟩ := hslice x hx v hv
    obtain ⟨F₁, hF₁, e₁⟩ := hslice x₁ hx₁ v hv
    rw [e, e₁]
    congr 1
    funext n
    simp only [integrand]
    rw [hTN x x₁ F F₁ (fun n => by rw [hF n, hF₁ n]) n]
  obtain ⟨Ω₀, hΩ₀⟩ := h₁ B P₀ c₀ χ δ (μx x₁ hx₁) hc₀ hP₀ hδ hδi
  have hagree : ∀ x hx F, (J x hx).val (T x F) = (Ω₀ (ξ + ι x)).val F := by
    intro x hx
    have hcont : Continuous[P₀.smoothInductionTopology δ (ξ + ι x), inferInstance]
        (Λ x hx - Ω₀ (ξ + ι x)).val := by
      exact continuous_sub_forms (P₀.smoothInductionTopology δ (ξ + ι x)) (hΛc x hx)
        (hΩ₀.continuous_of_finiteDimensional hδ (ξ + ι x))
    have htest : ∀ F : P₀.normalizedInductionSmooth δ (ξ + ι x),
        HasCompactSupport (fun n : c₀.domain => F.val (n.val⁻¹ * c₀.long)) →
          (Λ x hx - Ω₀ (ξ + ι x)).val F = 0 := by
      intro F hF
      change (Λ x hx).val F - (Ω₀ (ξ + ι x)).val F = 0
      rw [← (hμx x hx F hF).2, ← hΩ₀.integral_of_compactSlice hc₀.continuous _ F hF,
        sub_eq_zero]
      congr 1
      funext n
      simp only [integrand]
      rw [hind x hx _ (smooth_eval F _)]
    have hzero := (h₂ B P₀ c₀ χ δ (ξ + ι x) (Λ x hx - Ω₀ (ξ + ι x)) hc₀ hP₀ hδ hδi
      hcont (fun F hF => htest F (by simp only [hF]; exact HasCompactSupport.zero))).2 htest
    intro F
    have e := congrArg (fun L : Whittaker.functionals U χ (Ind P₀ δ (ξ + ι x)) => L.val F) hzero
    change (Λ x hx).val F - (Ω₀ (ξ + ι x)).val F = 0 at e
    exact sub_eq_zero.mp e
  exact ⟨_, Ω₀, hΩ₀, hagree⟩

end Descent

/-- **Reduction of Jacquet continuation for discrete series inducing data** to
the minimal case, Bruhat uniqueness, open-cell sections, the quotient in stages
and the Whittaker equivariance of convergent Jacquet integrals. -/
theorem cuspidalJacquetContinuation_of_inputs : CuspidalJacquetDescent.{u,v,b} := by
  intro h₁ h₂ h₃ h₄ h₅ 𝔸 _ _ _ _ _ G _ _ _ _ _ R B P U c χ σ ω hc hP hσ hd hω hconv
  obtain ⟨t₀, hconv⟩ := hconv
  obtain ⟨P₀, r, c₀, δ, ξ, ι, T, L, hc₀, hP₀, hδ, hδi, hTi, hTs, -, hTK, hsum, hLi, hLc, hLN⟩ :=
    h₄ B P c χ σ hc hP hσ hd
  let J : ∀ x ∈ P.positiveConeTranslate t₀, Whittaker.functionals U χ (Ind P σ x) :=
    fun x hx => integralFunctional h₅ hc hω x (hconv x hx)
  have hJ : ∀ x hx F, (J x hx).val F = ∫ n, integrand c χ ω F n ∂c.μ := fun _ _ _ => rfl
  have hJc : ∀ x hx, Continuous[P.smoothInductionTopology σ x, inferInstance] (J x hx).val :=
    fun x hx => continuous_of_integral hσ hω (J x hx) (fun F => ⟨hconv x hx F, rfl⟩)
  choose μ Ωi hΩi hi using fun i => stages_component (T := L i) (J := J)
    h₁ h₂ h₃ (hc₀ i) hP₀ hδ hδi (hLi i) (hLc i) (hLN i) hJ hJc
  let Ω₀ : ∀ η, Whittaker.functionals U χ (Ind P₀ δ η) := fun η => ∑ i, Ωi i η
  have hsumΩ : ∀ η F, (Ω₀ η).val F = ∑ i, (Ωi i η).val F := by
    intro η F
    simp only [Ω₀, Submodule.coe_sum, LinearMap.sum_apply]
  have hΩ₀ : ∀ p : ℂ → P₀.ComplexDual, ParameterLine p →
      ∀ f : ∀ z, P₀.normalizedInductionSmooth δ (p z), Flat δ p f →
        AnalyticOnNhd ℂ (fun z => (Ω₀ (p z)).val (f z)) Set.univ := by
    intro p hp f hf
    simp only [hsumΩ]
    exact Finset.analyticOnNhd_fun_sum Finset.univ fun i _ => (hΩi i).analytic p hp f hf
  have hagree : ∀ x hx F, (J x hx).val (T x F) = (Ω₀ (ξ + ι x)).val F := by
    intro x hx F
    rw [hsum, map_sum, hsumΩ]
    exact Finset.sum_congr rfl fun i _ => hi i x hx F
  have hker : ∀ x F, T x F = 0 → (Ω₀ (ξ + ι x)).val F = 0 :=
    stages_kernel hTK hΩ₀ t₀ (fun x hx F hF => by rw [← hagree x hx F, hF, map_zero])
  let Ω : ∀ x, Whittaker.functionals U χ (Ind P σ x) := fun x =>
    ⟨descendForm (T x) (hTs x) (Ω₀ (ξ + ι x)).val (hker x), fun u H => by
      obtain ⟨F, rfl⟩ := hTs x H
      change descendForm (T x) (hTs x) _ (hker x) (Ind P σ x u (T x F)) =
        (χ u : ℂ) * descendForm (T x) (hTs x) _ (hker x) (T x F)
      rw [← hTi, descendForm_apply, descendForm_apply]
      exact (Ω₀ (ξ + ι x)).property u F⟩
  have hΩ : ∀ x F, (Ω x).val (T x F) = (Ω₀ (ξ + ι x)).val F := fun x F =>
    descendForm_apply _ _ _ _ F
  refine ⟨Ω, ⟨t₀, fun x hx H => ?_⟩, stages_analytic hTK hTs hΩ₀ Ω hΩ⟩
  obtain ⟨F, rfl⟩ := hTs x H
  exact ⟨hconv x hx _, by rw [hΩ, ← hagree x hx F, hJ x hx]⟩

end Langlands.Endoscopy.GenericIntertwining.SmoothModel
