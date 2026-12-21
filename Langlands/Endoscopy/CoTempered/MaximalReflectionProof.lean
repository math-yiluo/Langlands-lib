import Langlands.Endoscopy.CoTempered.MaximalReflectionGeneral
import Langlands.Endoscopy.UnitaryGermProof

noncomputable section
namespace Langlands.Endoscopy.CoTempered.MaximalReflection
open Filter _root_.Topology MeasureTheory
open Langlands.Endoscopy.GenericIntertwining

universe u v

variable {G : Type u} [Group G] [TopologicalSpace G] [LocallyCompactSpace G]
  [NonarchimedeanGroup G] {V : Type v} [AddCommGroup V] [Module ℂ V] {D : Parabolic G}

section Basic
variable (σ : Representation ℂ D.M V)

theorem eval_ind (g : G) (f : D.sections σ) (x : G) :
    D.eval σ (D.ind σ g f) x = D.eval σ f (x * g) := rfl

theorem eval_add (f f' : D.sections σ) (x : G) :
    D.eval σ (f + f') x = D.eval σ f x + D.eval σ f' x := rfl

theorem eval_smul (c : ℂ) (f : D.sections σ) (x : G) :
    D.eval σ (c • f) x = c • D.eval σ f x := rfl

theorem eval_zero (x : G) : D.eval σ (0 : D.sections σ) x = 0 := rfl

theorem eval_cov (f : D.sections σ) (p : D.P) (x : G) :
    D.eval σ f ((p : G) * x) =
      (Langlands.twist D.half.toMonoidHom (σ.comp D.split.projection)) p (D.eval σ f x) :=
  f.1.2 p x

theorem sections_ext {f f' : D.sections σ} (h : ∀ x, D.eval σ f x = D.eval σ f' x) :
    f = f' :=
  Subtype.ext (Subtype.ext (funext h))

/-- Every section is right invariant under an open subgroup. -/
theorem exists_open_fixed (f : D.sections σ) :
    ∃ H : OpenSubgroup G, ∀ (x : G) (h : H), D.eval σ f (x * h) = D.eval σ f x := by
  obtain ⟨H, hH⟩ := f.property
  exact ⟨H, fun x h => congrArg (fun φ => φ.1 x) ((Representation.mem_invariants _ _).mp hH h)⟩

/-- Sections are locally constant. -/
theorem eventually_eval_eq (f : D.sections σ) (g : G) :
    ∀ᶠ y in 𝓝 g, D.eval σ f y = D.eval σ f g := by
  obtain ⟨H, hH⟩ := exists_open_fixed σ f
  have hc : Continuous fun y : G => g⁻¹ * y := continuous_const.mul continuous_id
  have hmem : ∀ᶠ y in 𝓝 g, g⁻¹ * y ∈ (H : Set G) :=
    hc.continuousAt.preimage_mem_nhds (by
      rw [inv_mul_cancel]; exact H.isOpen.mem_nhds H.one_mem)
  filter_upwards [hmem] with y hy
  have := hH g ⟨g⁻¹ * y, hy⟩
  simpa [mul_inv_cancel_left] using this

/-- Restriction of a section to `K`. -/
def res (K : Subgroup G) : D.sections σ →ₗ[ℂ] (K → V) where
  toFun f k := D.eval σ f k
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] theorem res_apply (K : Subgroup G) (f : D.sections σ) (k : K) :
    res σ K f k = D.eval σ f k := rfl

variable {σ}

theorem res_injective {K : Subgroup G} (hK : ∀ g : G, ∃ (p : D.P) (k : K), g = p.val * k.val) :
    Function.Injective (res σ K) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro f hf
  apply sections_ext
  intro g
  obtain ⟨p, k, rfl⟩ := hK g
  rw [eval_cov, eval_zero]
  have : D.eval σ f k = 0 := congrFun hf k
  rw [this, map_zero]

/-- Invariance under a subgroup of `K` is read off from the restriction to `K`. -/
theorem mem_fixed_iff {K : Subgroup G} (hK : ∀ g : G, ∃ (p : D.P) (k : K), g = p.val * k.val)
    {H : Subgroup G} (f : D.sections σ) :
    f ∈ fixedVectors (D.ind σ) H ↔
      ∀ (k : K) (h : H), D.eval σ f ((k : G) * h) = D.eval σ f k := by
  rw [fixedVectors, Representation.mem_invariants]
  constructor
  · intro hf k h
    exact congrArg (fun φ => D.eval σ φ k) (hf h)
  · intro hf h
    apply sections_ext
    intro x
    obtain ⟨p, k, rfl⟩ := hK x
    change D.eval σ f ((p : G) * k * h) = D.eval σ f ((p : G) * k)
    rw [mul_assoc, eval_cov, eval_cov, ← hf k h]

/-- Invariance under a subgroup of `K` passes between sections with equal restrictions to `K`. -/
theorem mem_fixed_of_res {K : Subgroup G} (hK : ∀ g : G, ∃ (p : D.P) (k : K), g = p.val * k.val)
    {σ₁ σ₂ : Representation ℂ D.M V} {H : Subgroup G} (hHK : H ≤ K)
    {f₁ : D.sections σ₁} {f₂ : D.sections σ₂} (h : ∀ k : K, D.eval σ₁ f₁ k = D.eval σ₂ f₂ k)
    (hf : f₁ ∈ fixedVectors (D.ind σ₁) H) : f₂ ∈ fixedVectors (D.ind σ₂) H := by
  rw [mem_fixed_iff hK] at hf ⊢
  intro k x
  have hk : (k : G) * x ∈ K := K.mul_mem k.2 (hHK x.2)
  rw [← h k, ← h ⟨_, hk⟩]
  exact hf k x

section Pairing
variable (σ : Representation ℂ D.M V) (b : V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ)

theorem continuous_integrand (f f' : D.sections σ) :
    Continuous fun g => b (D.eval σ f g) (D.eval σ f' g) := by
  rw [continuous_iff_continuousAt]
  intro g
  apply (continuousAt_const (y := b (D.eval σ f g) (D.eval σ f' g))).congr
  filter_upwards [eventually_eval_eq σ f g, eventually_eval_eq σ f' g] with y hy hy'
  rw [hy, hy']

variable [MeasurableSpace G] [BorelSpace G] {K : Subgroup G} (hKc : IsCompact (K : Set G))
  (hKo : IsOpen (K : Set G)) (ν : Measure G) [IsFiniteMeasureOnCompacts ν]

include hKc hKo in
theorem integrable_integrand (f f' : D.sections σ) :
    Integrable (fun g => b (D.eval σ f g) (D.eval σ f' g)) (ν.restrict K) :=
  (continuous_integrand σ b f f').continuousOn.integrableOn_compact' hKc hKo.measurableSet

omit [IsFiniteMeasureOnCompacts ν] in
include hKo in
theorem pairing_congr {σ₁ σ₂ : Representation ℂ D.M V} {f₁ f₁' : D.sections σ₁}
    {f₂ f₂' : D.sections σ₂} (h : ∀ k : K, D.eval σ₁ f₁ k = D.eval σ₂ f₂ k)
    (h' : ∀ k : K, D.eval σ₁ f₁' k = D.eval σ₂ f₂' k) :
    pairing K ν b σ₁ f₁ f₁' = pairing K ν b σ₂ f₂ f₂' := by
  unfold pairing
  refine setIntegral_congr_fun hKo.measurableSet (fun g hg => ?_)
  rw [h ⟨g, hg⟩, h' ⟨g, hg⟩]

omit [BorelSpace G] [IsFiniteMeasureOnCompacts ν] in
theorem pairing_conj (hb : IsInner b) (f f' : D.sections σ) :
    starRingEnd ℂ (pairing K ν b σ f' f) = pairing K ν b σ f f' := by
  unfold pairing
  rw [← integral_conj]
  congr 1
  funext g
  exact hb.1 _ _

include hKc hKo in
theorem pairing_add_left (f f' f'' : D.sections σ) :
    pairing K ν b σ (f + f') f'' = pairing K ν b σ f f'' + pairing K ν b σ f' f'' := by
  unfold pairing
  rw [← integral_add (integrable_integrand σ b hKc hKo ν f f'')
    (integrable_integrand σ b hKc hKo ν f' f'')]
  congr 1
  funext g
  rw [eval_add, map_add, LinearMap.add_apply]

omit [BorelSpace G] [IsFiniteMeasureOnCompacts ν] in
theorem pairing_smul_left (c : ℂ) (f f' : D.sections σ) :
    pairing K ν b σ (c • f) f' = starRingEnd ℂ c * pairing K ν b σ f f' := by
  unfold pairing
  rw [← integral_const_mul]
  congr 1
  funext g
  rw [eval_smul, LinearMap.map_smulₛₗ, LinearMap.smul_apply, smul_eq_mul]

theorem re_self_nonneg (hb : IsInner b) (x : V) : 0 ≤ (b x x).re := by
  by_cases hx : x = 0
  · simp [hx]
  · exact (hb.2 x hx).le

include hKc hKo in
theorem pairing_re_nonneg (hb : IsInner b) (f : D.sections σ) :
    0 ≤ (pairing K ν b σ f f).re := by
  unfold pairing
  have := integral_re (integrable_integrand σ b hKc hKo ν f f)
  simp only [RCLike.re_to_complex] at this
  rw [← this]
  exact integral_nonneg fun g => re_self_nonneg b hb _

include hKc hKo in
theorem pairing_self_eq_zero (hK : ∀ g : G, ∃ (p : D.P) (k : K), g = p.val * k.val)
    [ν.IsOpenPosMeasure] (hb : IsInner b) (f : D.sections σ)
    (h : pairing K ν b σ f f = 0) : f = 0 := by
  apply res_injective hK
  rw [map_zero]
  funext k
  by_contra hk0
  have hk : D.eval σ f k ≠ 0 := hk0
  set F : G → ℝ := fun g => (b (D.eval σ f g) (D.eval σ f g)).re with hFdef
  have hF0 : 0 ≤ F := fun g => re_self_nonneg b hb _
  have hint : Integrable F (ν.restrict K) := by
    have := (integrable_integrand σ b hKc hKo ν f f).re
    simpa only [RCLike.re_to_complex] using this
  have hzero : ∫ g, F g ∂(ν.restrict K) = 0 := by
    have h1 := integral_re (integrable_integrand σ b hKc hKo ν f f)
    simp only [RCLike.re_to_complex] at h1
    have h2 := congrArg Complex.re h
    unfold pairing at h2
    rw [← h1] at h2
    simpa using h2
  have hae := (integral_eq_zero_iff_of_nonneg hF0 hint).mp hzero
  rw [EventuallyEq, ae_iff] at hae
  obtain ⟨t, ht, hto, hkt⟩ := eventually_nhds_iff.mp (eventually_eval_eq σ f k)
  have hpos : 0 < ν (t ∩ K) := (hto.inter hKo).measure_pos ν ⟨k, hkt, k.2⟩
  have hsub : t ⊆ {g | ¬F g = (0 : G → ℝ) g} := by
    intro g hg
    show ¬(b (D.eval σ f g) (D.eval σ f g)).re = 0
    rw [ht g hg]
    exact (hb.2 _ hk).ne'
  have := measure_mono (μ := ν.restrict K) hsub
  rw [hae, Measure.restrict_apply hto.measurableSet] at this
  exact absurd (le_zero_iff.mp this) hpos.ne'

end Pairing

end Basic

theorem exists_open_mem_fixed (σ : Representation ℂ D.M V) (f : D.sections σ) :
    ∃ H : OpenSubgroup G, f ∈ fixedVectors (D.ind σ) H.toSubgroup := by
  obtain ⟨H, hH⟩ := exists_open_fixed σ f
  exact ⟨H, (Representation.mem_invariants _ _).mpr fun h => sections_ext σ fun x => hH x h⟩

omit [TopologicalSpace G] [LocallyCompactSpace G] [NonarchimedeanGroup G] in
theorem fixedVectors_anti {W : Type*} [AddCommGroup W] [Module ℂ W]
    {ρ : Representation ℂ G W} {H₁ H₂ : Subgroup G} (h : H₁ ≤ H₂) :
    fixedVectors ρ H₂ ≤ fixedVectors ρ H₁ := by
  intro v hv
  rw [fixedVectors, Representation.mem_invariants] at hv ⊢
  intro g
  exact hv ⟨g, h g.2⟩

omit [TopologicalSpace G] [LocallyCompactSpace G] [NonarchimedeanGroup G] in
theorem map_mem_fixed {W₁ W₂ : Type*} [AddCommGroup W₁] [Module ℂ W₁] [AddCommGroup W₂]
    [Module ℂ W₂] {ρ₁ : Representation ℂ G W₁} {ρ₂ : Representation ℂ G W₂}
    (T : ρ₁.IntertwiningMap ρ₂) {H : Subgroup G} {v : W₁} (hv : v ∈ fixedVectors ρ₁ H) :
    T v ∈ fixedVectors ρ₂ H := by
  rw [fixedVectors, Representation.mem_invariants] at hv ⊢
  intro h
  change ρ₂ h (T v) = T v
  rw [← T.isIntertwining]
  exact congrArg T (hv h)

/-- A function into a finite-dimensional space whose coordinates along a separating set of
functionals are meromorphic has every coordinate meromorphic. -/
theorem meromorphicAt_of_separating {U : Type*} [AddCommGroup U] [Module ℂ U]
    [FiniteDimensional ℂ U] (g : ℂ → U) (S : Set (Module.Dual ℂ U))
    (hS : ∀ u, (∀ φ ∈ S, φ u = 0) → u = 0)
    (hg : ∀ φ ∈ S, MeromorphicAt (fun z => φ (g z)) 0) (l : Module.Dual ℂ U) :
    MeromorphicAt (fun z => l (g z)) 0 := by
  let M : Submodule ℂ (Module.Dual ℂ U) :=
    { carrier := {φ | MeromorphicAt (fun z => φ (g z)) 0}
      add_mem' := fun {φ ψ} hφ hψ => by
        show MeromorphicAt (fun z => φ (g z) + ψ (g z)) 0
        exact hφ.add hψ
      zero_mem' := by
        show MeromorphicAt (fun _ => (0 : ℂ)) 0
        exact MeromorphicAt.const 0 0
      smul_mem' := fun c φ hφ => by
        show MeromorphicAt (fun z => c * φ (g z)) 0
        exact (MeromorphicAt.const c 0).mul hφ }
  have hco : M.dualCoannihilator = ⊥ := by
    rw [eq_bot_iff]
    intro u hu
    rw [Submodule.mem_bot]
    exact hS u fun φ hφ => (Submodule.mem_dualCoannihilator u).mp hu φ (hg φ hφ)
  have htop : M = ⊤ := by
    rw [← Subspace.dualCoannihilator_dualAnnihilator_eq (W := M), hco,
      Submodule.dualAnnihilator_bot]
  have hl : l ∈ M := htop ▸ Submodule.mem_top
  exact hl

section Transport
variable {K : Subgroup G} (hK : ∀ g : G, ∃ (p : D.P) (k : K), g = p.val * k.val)
  {σ : ℂ → Representation ℂ D.M V}
  (hσ : ∀ (z : ℂ) (f₁ : D.sections (σ z)), ∃ f, Flat D K σ f ∧ f z = f₁)

variable (K σ) in
/-- The common space of restrictions to `K` of the sections along the line. -/
def model : Submodule ℂ (K → V) := LinearMap.range (res (σ 0) K)

include hσ in
theorem range_res (z : ℂ) : LinearMap.range (res (σ z) K) = model K σ := by
  apply le_antisymm
  · rintro _ ⟨f₁, rfl⟩
    obtain ⟨F, hF, rfl⟩ := hσ z f₁
    exact ⟨F 0, funext fun k => (hF z k k.2).symm⟩
  · rintro _ ⟨f₀, rfl⟩
    obtain ⟨F, hF, rfl⟩ := hσ 0 f₀
    exact ⟨F z, funext fun k => hF z k k.2⟩

/-- The identification of the sections at `z` with the common model, by restriction to `K`. -/
def chart (z : ℂ) : D.sections (σ z) ≃ₗ[ℂ] model K σ :=
  (LinearEquiv.ofInjective (res (σ z) K) (res_injective hK)).trans
    (LinearEquiv.ofEq _ _ (range_res hσ z))

theorem chart_apply (z : ℂ) (f : D.sections (σ z)) (k : K) :
    (chart hK hσ z f : K → V) k = D.eval (σ z) f k := rfl

theorem chart_symm_apply (z : ℂ) (x : model K σ) (k : K) :
    D.eval (σ z) ((chart hK hσ z).symm x) k = (x : K → V) k := by
  conv_rhs => rw [← (chart hK hσ z).apply_symm_apply x]
  rfl

theorem chart_flat {F : ∀ z, D.sections (σ z)} (hF : Flat D K σ F) (z : ℂ) :
    chart hK hσ z (F z) = chart hK hσ 0 (F 0) :=
  Subtype.ext (funext fun k => hF z k k.2)

end Transport

section Operators
variable {K : Subgroup G} (hK : ∀ g : G, ∃ (p : D.P) (k : K), g = p.val * k.val)
  {σ τ : ℂ → Representation ℂ D.M V}
  (hσ : ∀ (z : ℂ) (f₁ : D.sections (σ z)), ∃ f, Flat D K σ f ∧ f z = f₁)
  (hτ : ∀ (z : ℂ) (g₁ : D.sections (τ z)), ∃ g, Flat D K τ g ∧ g z = g₁)
  (c : ℂ → ℂ) (T : ∀ s, (D.ind (σ s)).IntertwiningMap (D.ind (τ s)))

/-- The operator family `c(z) T(z)` transported to the common models. -/
def op (z : ℂ) : model K σ →ₗ[ℂ] model K τ :=
  (chart hK hτ z).toLinearMap ∘ₗ (c z • (T z).toLinearMap) ∘ₗ (chart hK hσ z).symm.toLinearMap

theorem op_chart (z : ℂ) (f : D.sections (σ z)) :
    op hK hσ hτ c T z (chart hK hσ z f) = chart hK hτ z (c z • T z f) := by
  change chart hK hτ z (c z • (T z).toLinearMap ((chart hK hσ z).symm (chart hK hσ z f))) = _
  rw [LinearEquiv.symm_apply_apply]
  rfl

theorem op_apply (z : ℂ) (f : D.sections (σ z)) (k : K) :
    (op hK hσ hτ c T z (chart hK hσ z f) : K → V) k = c z • D.eval (τ z) (T z f) k := by
  rw [op_chart]
  rfl

theorem meromorphicFamily_op (hKo : IsOpen (K : Set G)) (hadm : IsAdmissible (D.ind (τ 0)))
    (hc : AnalyticAt ℂ c 0) (hT : Continued K T) :
    UnitaryGerm.MeromorphicFamily (op hK hσ hτ c T) := by
  intro x
  obtain ⟨f₀, rfl⟩ := (chart hK hσ 0).surjective x
  obtain ⟨F, hF, rfl⟩ := hσ 0 f₀
  obtain ⟨H, hH⟩ := exists_open_mem_fixed (σ 0) (F 0)
  let K' : OpenSubgroup G := { toSubgroup := K, isOpen' := hKo }
  let H' : OpenSubgroup G := H ⊓ K'
  have hH'K : H'.toSubgroup ≤ K := fun h hh => (OpenSubgroup.mem_inf.mp hh).2
  have hH'H : H'.toSubgroup ≤ H.toSubgroup := fun h hh => (OpenSubgroup.mem_inf.mp hh).1
  have hval : ∀ z, op hK hσ hτ c T z (chart hK hσ 0 (F 0)) = chart hK hτ z (c z • T z (F z)) := by
    intro z
    rw [← chart_flat hK hσ hF z, op_chart]
  have hfix : ∀ z, c z • T z (F z) ∈ fixedVectors (D.ind (τ z)) H'.toSubgroup := by
    intro z
    have h1 : F z ∈ fixedVectors (D.ind (σ z)) H'.toSubgroup :=
      mem_fixed_of_res hK hH'K (fun k => (hF z k k.2).symm) (fixedVectors_anti hH'H hH)
    exact Submodule.smul_mem _ _ (map_mem_fixed (T z) h1)
  let U : Submodule ℂ (model K τ) :=
    (fixedVectors (D.ind (τ 0)) H'.toSubgroup).map (chart hK hτ 0).toLinearMap
  have : Module.Finite ℂ (fixedVectors (D.ind (τ 0)) H'.toSubgroup) := hadm.2 H'
  have hUfin : FiniteDimensional ℂ U := Module.Finite.map _ _
  have hmem : ∀ z, op hK hσ hτ c T z (chart hK hσ 0 (F 0)) ∈ U := by
    intro z
    rw [hval]
    refine ⟨(chart hK hτ 0).symm (chart hK hτ z (c z • T z (F z))), ?_, ?_⟩
    · exact mem_fixed_of_res hK hH'K
        (fun k => by rw [chart_symm_apply]; rfl) (hfix z)
    · exact (chart hK hτ 0).apply_symm_apply _
  refine ⟨⟨U, hUfin, Eventually.of_forall hmem⟩, fun l => ?_⟩
  let g : ℂ → U := fun z => ⟨_, hmem z⟩
  let S : Set (Module.Dual ℂ U) := {φ | ∃ (k : K) (ω : Module.Dual ℂ V),
    φ = ω ∘ₗ LinearMap.proj k ∘ₗ (model K τ).subtype ∘ₗ U.subtype}
  have hS : ∀ u, (∀ φ ∈ S, φ u = 0) → u = 0 := by
    intro u hu
    apply Subtype.ext
    apply Subtype.ext
    funext k
    exact (Module.forall_dual_apply_eq_zero_iff ℂ _).mp fun ω => hu _ ⟨k, ω, rfl⟩
  have hg : ∀ φ ∈ S, MeromorphicAt (fun z => φ (g z)) 0 := by
    rintro _ ⟨k, ω, rfl⟩
    have : (fun z => (ω ∘ₗ LinearMap.proj k ∘ₗ (model K τ).subtype ∘ₗ U.subtype) (g z)) =
        fun z => c z * coeff T F k ω z := by
      funext z
      change ω ((op hK hσ hτ c T z (chart hK hσ 0 (F 0)) : K → V) k) = _
      rw [hval]
      change ω (D.eval (τ z) (c z • T z (F z)) k) = _
      rw [eval_smul, map_smul, smul_eq_mul]
      rfl
    rw [this]
    exact hc.meromorphicAt.mul (hT.meromorphic F hF k ω)
  have := meromorphicAt_of_separating g S hS hg (l ∘ₗ U.subtype)
  exact this

theorem eq_of_dual {v w : V} (h : ∀ ω : Module.Dual ℂ V, ω v = ω w) : v = w := by
  rw [← sub_eq_zero]
  exact (Module.forall_dual_apply_eq_zero_iff ℂ _).mp fun ω => by rw [map_sub, h, sub_self]

/-- The value of the specialization at `0` is the operator `c(0) T(0)`. -/
theorem op_value_eq (hc : AnalyticAt ℂ c 0) (hc0 : c 0 ≠ 0) (hT : Continued K T)
    {Φ : model K σ →ₗ[ℂ] model K τ} (hΦ : UnitaryGerm.Value (op hK hσ hτ c T) Φ)
    (f₀ : D.sections (σ 0)) : chart hK hτ 0 (c 0 • T 0 f₀) = Φ (chart hK hσ 0 f₀) := by
  obtain ⟨F, hF, rfl⟩ := hσ 0 f₀
  apply Subtype.ext
  funext k
  apply eq_of_dual
  intro ω
  let l : Module.Dual ℂ (model K τ) := ω ∘ₗ LinearMap.proj k ∘ₗ (model K τ).subtype
  obtain ⟨g, hg, hg0, hfg⟩ := hΦ (chart hK hσ 0 (F 0)) l
  have hval : ∀ z, l (op hK hσ hτ c T z (chart hK hσ 0 (F 0))) = c z * coeff T F k ω z := by
    intro z
    rw [← chart_flat hK hσ hF z]
    change ω ((op hK hσ hτ c T z (chart hK hσ z (F z)) : K → V) k) = _
    rw [op_apply, map_smul, smul_eq_mul]
    rfl
  have hcne : ∀ᶠ z in 𝓝 (0 : ℂ), c z ≠ 0 := hc.continuousAt.eventually_ne hc0
  have htend : Tendsto (coeff T F k ω) (𝓝[≠] 0) (𝓝 (g 0 / c 0)) := by
    have h1 : Tendsto (fun z => g z / c z) (𝓝[≠] 0) (𝓝 (g 0 / c 0)) :=
      (hg.continuousAt.div hc.continuousAt hc0).tendsto.mono_left nhdsWithin_le_nhds
    apply h1.congr'
    filter_upwards [hfg, nhdsWithin_le_nhds hcne] with z hz hcz
    have hz' : l (op hK hσ hτ c T z (chart hK hσ 0 (F 0))) = g z := hz
    rw [← hz', hval, mul_div_cancel_left₀ _ hcz]
  have h0 := hT.value F hF k ω _ htend
  change ω (c 0 • D.eval (τ 0) (T 0 (F 0)) k) = l (Φ (chart hK hσ 0 (F 0)))
  rw [map_smul, smul_eq_mul, ← hg0]
  change c 0 * coeff T F k ω 0 = g 0
  rw [h0]
  field_simp

/-- Regularity at `0` of the restrictions to `K` along flat families. -/
theorem op_regular (hc : AnalyticAt ℂ c 0) (hc0 : c 0 ≠ 0) (hT : Continued K T)
    {Φ : model K σ →ₗ[ℂ] model K τ} (hΦ : UnitaryGerm.Value (op hK hσ hτ c T) Φ)
    (F : ∀ s, D.sections (σ s)) (hF : Flat D K σ F) (l : Module.Dual ℂ (K → V)) :
    AnalyticAt ℂ (fun s => l (fun k : K => D.eval (τ s) (T s (F s)) k)) 0 := by
  let l' : Module.Dual ℂ (model K τ) := l ∘ₗ (model K τ).subtype
  obtain ⟨g, hg, hg0, hfg⟩ := hΦ (chart hK hσ 0 (F 0)) l'
  have hval : ∀ z, l' (op hK hσ hτ c T z (chart hK hσ 0 (F 0))) =
      c z * l (fun k : K => D.eval (τ z) (T z (F z)) k) := by
    intro z
    rw [← chart_flat hK hσ hF z, op_chart]
    change l (fun k : K => D.eval (τ z) (c z • T z (F z)) k) = _
    rw [← smul_eq_mul, ← map_smul l]
    rfl
  have h0 : l' (op hK hσ hτ c T 0 (chart hK hσ 0 (F 0))) = g 0 := by
    rw [hg0, op_chart, op_value_eq hK hσ hτ c T hc hc0 hT hΦ]
  have hcne : ∀ᶠ z in 𝓝 (0 : ℂ), c z ≠ 0 := hc.continuousAt.eventually_ne hc0
  apply (hg.div hc hc0).congr
  filter_upwards [eventually_nhdsWithin_iff.mp hfg, hcne] with z hz hcz
  by_cases hz0 : z = 0
  · subst hz0
    show g 0 / c 0 = _
    rw [← h0, hval, mul_div_cancel_left₀ _ hcz]
  · have hz' : l' (op hK hσ hτ c T z (chart hK hσ 0 (F 0))) = g z := hz hz0
    show g z / c z = _
    rw [← hz', hval, mul_div_cancel_left₀ _ hcz]

end Operators

section Core
variable [MeasurableSpace G] [BorelSpace G] {K : Subgroup G}
  (hK : ∀ g : G, ∃ (p : D.P) (k : K), g = p.val * k.val)
  (hKc : IsCompact (K : Set G)) (hKo : IsOpen (K : Set G))
  (ν : Measure G) [IsFiniteMeasureOnCompacts ν] [ν.IsOpenPosMeasure]
  {σ₀ : Representation ℂ D.M V} (b : V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ) (hb : IsInner b)

variable {M : Type*} [AddCommGroup M] [Module ℂ M] (φ : M ≃ₗ[ℂ] D.sections σ₀)

/-- The inner product of the compact model, transported along `φ`. -/
@[instance_reducible]
def core : InnerProductSpace.Core ℂ M where
  inner x y := pairing K ν b σ₀ (φ x) (φ y)
  conj_inner_symm x y := pairing_conj σ₀ b ν hb (φ x) (φ y)
  re_inner_nonneg x := pairing_re_nonneg σ₀ b hKc hKo ν hb (φ x)
  add_left x y z := by
    show pairing K ν b σ₀ (φ (x + y)) (φ z) = _
    rw [map_add]
    exact pairing_add_left σ₀ b hKc hKo ν _ _ _
  smul_left x y r := by
    show pairing K ν b σ₀ (φ (r • x)) (φ y) = _
    rw [map_smul]
    exact pairing_smul_left σ₀ b ν r _ _
  definite x h := φ.injective (by
    rw [map_zero]
    exact pairing_self_eq_zero σ₀ b hKc hKo ν hK hb _ h)

theorem core_inner (x y : M) :
    (core hK hKc hKo ν b hb φ).inner x y = pairing K ν b σ₀ (φ x) (φ y) := rfl

end Core

section Axis

theorem tendsto_axis :
    Tendsto (fun t : ℝ => (t : ℂ) * Complex.I) (𝓝[≠] 0) (𝓝[{s : ℂ | s.re = 0} \ {0}] 0) := by
  apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
  · have hc : Continuous fun t : ℝ => (t : ℂ) * Complex.I := by fun_prop
    have := hc.tendsto 0
    simpa using this.mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with t ht
    refine ⟨by simp, ?_⟩
    exact mul_ne_zero (Complex.ofReal_ne_zero.mpr ht) Complex.I_ne_zero

theorem axis_le_imaginaryAxis : UnitaryGerm.axis ≤ imaginaryAxis := tendsto_axis

theorem imaginaryAxis_le : imaginaryAxis ≤ 𝓝[≠] (0 : ℂ) :=
  nhdsWithin_mono _ (Set.sdiff_subset_compl _ _)

theorem axis_le : UnitaryGerm.axis ≤ 𝓝[≠] (0 : ℂ) :=
  axis_le_imaginaryAxis.trans imaginaryAxis_le

instance axis_neBot : UnitaryGerm.axis.NeBot := by
  unfold UnitaryGerm.axis
  infer_instance

theorem tendsto_of_extendsAtZero {f : ℂ → ℂ} {a : ℂ} (h : LocalFactor.ExtendsAtZero f a) :
    Tendsto f (𝓝[≠] 0) (𝓝 a) := by
  obtain ⟨g, hg, hg0, hfg⟩ := h
  have : Tendsto g (𝓝[≠] 0) (𝓝 a) := by
    rw [← hg0]
    exact hg.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  exact this.congr' hfg.symm

end Axis

section Unitary

/-- Pairing with a fixed vector, as a linear functional in the second variable. -/
def coreRight {W : Type*} [AddCommGroup W] [Module ℂ W] (B : InnerProductSpace.Core ℂ W)
    (y : W) : Module.Dual ℂ W where
  toFun w := B.inner y w
  map_add' w w' := by
    show B.inner y (w + w') = B.inner y w + B.inner y w'
    rw [← B.conj_inner_symm, B.add_left, map_add, B.conj_inner_symm, B.conj_inner_symm]
  map_smul' c w := by
    show B.inner y (c • w) = c * B.inner y w
    rw [← B.conj_inner_symm, B.smul_left, map_mul, B.conj_inner_symm, Complex.conj_conj]

/-- The adjunction on the axis passes to the values at `0`. -/
theorem inner_value {X W : Type*} [AddCommGroup X] [Module ℂ X] [AddCommGroup W] [Module ℂ W]
    (A : InnerProductSpace.Core ℂ X) (B : InnerProductSpace.Core ℂ W)
    (R : ℂ → X →ₗ[ℂ] W) (S : ℂ → W →ₗ[ℂ] X) (Φ : X ≃ₗ[ℂ] W)
    (hR : UnitaryGerm.Value R Φ.toLinearMap) (hS : UnitaryGerm.Value S Φ.symm.toLinearMap)
    (hlaws : UnitaryGerm.AxisLaws A B R S) (x : X) (y : W) :
    B.inner (Φ x) y = A.inner x (Φ.symm y) := by
  have h1 := (tendsto_of_extendsAtZero (hR x (coreRight B y))).mono_left axis_le
  have h2 := (tendsto_of_extendsAtZero (hS y (coreRight A x))).mono_left axis_le
  have h3 : Tendsto (fun z => coreRight B y (R z x)) UnitaryGerm.axis
      (𝓝 (starRingEnd ℂ (A.inner x (Φ.symm y)))) := by
    apply ((Complex.continuous_conj.tendsto _).comp h2).congr'
    filter_upwards [hlaws.2.2 x y] with z hz
    show starRingEnd ℂ (A.inner x (S z y)) = B.inner y (R z x)
    rw [← hz, B.conj_inner_symm]
  have h4 : B.inner y (Φ x) = starRingEnd ℂ (A.inner x (Φ.symm y)) := tendsto_nhds_unique h1 h3
  rw [← B.conj_inner_symm, h4, Complex.conj_conj]

end Unitary

section Main
variable [MeasurableSpace G] [BorelSpace G] {K : Subgroup G}
  (hK : ∀ g : G, ∃ (p : D.P) (k : K), g = p.val * k.val)
  (hKc : IsCompact (K : Set G)) (hKo : IsOpen (K : Set G))
  (ν : Measure G) [IsFiniteMeasureOnCompacts ν] [ν.IsOpenPosMeasure]
  (b : V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ) (hb : IsInner b)
  {σ τ : ℂ → Representation ℂ D.M V}
  (hσ : ∀ (z : ℂ) (f₁ : D.sections (σ z)), ∃ f, Flat D K σ f ∧ f z = f₁)
  (hτ : ∀ (z : ℂ) (g₁ : D.sections (τ z)), ∃ g, Flat D K τ g ∧ g z = g₁)

theorem pairing_chart (z : ℂ) (f f' : D.sections (σ z)) :
    pairing K ν b (σ z) f f' =
      (core hK hKc hKo ν b hb (chart hK hσ 0).symm).inner (chart hK hσ z f) (chart hK hσ z f') := by
  rw [core_inner]
  exact pairing_congr b hKo ν (fun k => by rw [chart_symm_apply]; rfl)
    (fun k => by rw [chart_symm_apply]; rfl)

theorem axisLaws (e : ℂ → ℂ) (R : ∀ s, (D.ind (σ s)).IntertwiningMap (D.ind (τ s)))
    (R' : ∀ s, (D.ind (τ s)).IntertwiningMap (D.ind (σ s)))
    (hinv : ∀ᶠ s in 𝓝[≠] (0 : ℂ),
      (∀ f, R' s (e s • R s f) = f) ∧ ∀ g, e s • R s (R' s g) = g)
    (hadj : ∀ᶠ s in imaginaryAxis, ∀ f g,
      pairing K ν b (τ s) (e s • R s f) g = pairing K ν b (σ s) f (R' s g)) :
    UnitaryGerm.AxisLaws (core hK hKc hKo ν b hb (chart hK hσ 0).symm)
      (core hK hKc hKo ν b hb (chart hK hτ 0).symm)
      (op hK hσ hτ e R) (op hK hτ hσ (fun _ => 1) R') := by
  refine ⟨fun x => ?_, fun y => ?_, fun x y => ?_⟩
  · filter_upwards [axis_le hinv] with z hz
    obtain ⟨f, rfl⟩ := (chart hK hσ z).surjective x
    simp only [op_chart, one_smul]
    rw [hz.1]
  · filter_upwards [axis_le hinv] with z hz
    obtain ⟨g, rfl⟩ := (chart hK hτ z).surjective y
    simp only [op_chart, one_smul]
    rw [hz.2]
  · filter_upwards [axis_le_imaginaryAxis hadj] with z hz
    obtain ⟨f, rfl⟩ := (chart hK hσ z).surjective x
    obtain ⟨g, rfl⟩ := (chart hK hτ z).surjective y
    simp only [op_chart, one_smul]
    rw [← pairing_chart hK hKc hKo ν b hb hτ, ← pairing_chart hK hKc hKo ν b hb hσ]
    exact hz f g

end Main

section Final

/-- The general statement, from the specialization of opposite families on a line. -/
theorem general_of_specialization
    (hspec : UnitaryGerm.SpecializationStatement.{max u v, max u v}) :
    MaximalReflectionGeneral.MaximalReflectionGeneralStatement.{u, v} := by
  intro G _ _ _ _ _ _ V _ _ D K ν ls ε hw π a b _ μ r e S A R R' hKc hKo hK hν _ _ _
    hadmσ hadmτ hb hσ hτ hN he he0 hR' hinv hadj
  have hR : Continued K R := hN.toContinued
  have hlaws := axisLaws hK hKc hKo ν b hb hσ hτ e R R' hinv hadj
  obtain ⟨Φ, hΦ, hΦ'⟩ := hspec
    (core hK hKc hKo ν b hb (chart hK hσ 0).symm)
    (core hK hKc hKo ν b hb (chart hK hτ 0).symm)
    (op hK hσ hτ e R) (op hK hτ hσ (fun _ => 1) R')
    (meromorphicFamily_op hK hσ hτ e R hKo hadmτ he hR)
    (meromorphicFamily_op hK hτ hσ (fun _ => 1) R' hKo hadmσ analyticAt_const hR') hlaws
  have hval : ∀ f₀, chart hK hτ 0 (e 0 • R 0 f₀) = Φ (chart hK hσ 0 f₀) :=
    fun f₀ => op_value_eq hK hσ hτ e R he he0 hR hΦ f₀
  have hval' : ∀ g₀, chart hK hσ 0 (R' 0 g₀) = Φ.symm (chart hK hτ 0 g₀) := by
    intro g₀
    have := op_value_eq hK hτ hσ (fun _ => 1) R' analyticAt_const one_ne_zero hR' hΦ' g₀
    simpa using this
  have hinv1 : ∀ f, R' 0 (e 0 • R 0 f) = f := by
    intro f
    apply (chart hK hσ 0).injective
    rw [hval', hval, LinearEquiv.symm_apply_apply]
  have hinv2 : ∀ g, e 0 • R 0 (R' 0 g) = g := by
    intro g
    apply (chart hK hτ 0).injective
    rw [hval, hval', LinearEquiv.apply_symm_apply]
  refine ⟨fun f hf l => op_regular hK hσ hτ e R he he0 hR hΦ f hf l,
    fun g hg l => op_regular hK hτ hσ (fun _ => 1) R' analyticAt_const one_ne_zero hR' hΦ' g hg l,
    ⟨fun f f' h => ?_, fun g => ⟨e 0 • R' 0 g, ?_⟩⟩, hinv1, hinv2, fun f f' => ?_⟩
  · rw [← hinv1 f, ← hinv1 f', h]
  · rw [map_smul]
    exact hinv2 g
  · rw [pairing_chart hK hKc hKo ν b hb hτ 0 (e 0 • R 0 f) (e 0 • R 0 f'),
      pairing_chart hK hKc hKo ν b hb hσ 0 f f', hval, hval,
      inner_value _ _ _ _ Φ hΦ hΦ' hlaws, LinearEquiv.symm_apply_apply]

end Final

/-- `MaximalReflectionGeneralStatement`, from the specialization theorem of
`Langlands.Endoscopy.UnitaryGermProof`. -/
theorem maximalReflectionGeneral :
    MaximalReflectionGeneral.MaximalReflectionGeneralStatement.{u, v} :=
  general_of_specialization UnitaryGerm.specialization.{max u v, max u v}

end Langlands.Endoscopy.CoTempered.MaximalReflection
