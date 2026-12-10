import Langlands.Covering.CentralCoverTorusIntertwiningReduction
import Langlands.Analysis.Meromorphic.RootFactorizedExpansion
import Langlands.Covering.CentralCoverContinuationValueUniqueness

/-! # The functional equation for smooth torus sections on one covering

The functional equation of Eisenstein series for smooth torus sections
(`coverSmoothTorus_functionalEquation`) is deduced from the `K_∞`-finite one
(`CoverEisensteinFunctionalEquationStatement`). Both sides are continuous functions on the
covering; they are compared through their averages against the isotypic weights of the
preimage of `K_∞`. For an averaged section, the averaged continued intertwining operator is
expanded in finitely many linearly independent compact-finite sections with meromorphic
coefficients (`exists_independent_expansion_of_continuation`), to which the `K_∞`-finite
functional equation applies; uniqueness of meromorphic continuation compares the result with
the averaged target Eisenstein continuation.
-/

noncomputable section

universe u v

open AlgebraicGeometry CategoryTheory Filter MeasureTheory Set Topology
open scoped CategoryTheory.MonObj Manifold

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Covering.CentralCover

open Langlands.Analysis.Meromorphic Langlands.GroupScheme Langlands.Global AdelicGroupPoints
open Langlands.Global.InfiniteAdelicGroupPoints Langlands.Automorphic.GroupSchemeFunctions

section Germs

variable {F : Type u} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left]
  {E : Type v} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
  {π : E →* AdelicGroupPoints F G} (σ : rationalSubgroup F G →* E)
  {d N : ℕ} (hsmooth : SmoothOfRelativeDimension d G.X.hom)
  (hcalc : AdelicDifferentialCommutator F G hsmooth)
  (rho : MatrixRepresentation G (Fin N)) (hN : 0 < N) (hrho : IsClosedSubgroup rho)
  {X : Type*} [AddCommGroup X] [Module ℂ X]

omit [IsTopologicalGroup E] in
/-- Local meromorphic germs in spaces of uniform moderate growth make every observation which is
a continuous linear form on these spaces meromorphic in coordinates, with the same domain. -/
theorem isMeromorphicInCoordinatesOn_observation_of_frechetGerms [FiniteDimensional ℂ X]
    {c : X → E → ℂ} {D : Set X}
    (hgerm : ∀ (n : ℕ) (e : (Fin n → ℂ) ≃ₗ[ℂ] X) (s₀ : Fin n → ℂ),
      ∃ W : TopologicalSpace.Opens (Fin n → ℂ), s₀ ∈ W ∧
        ∃ (R : ℝ) (L : Subgroup E), IsFiniteLevelSubgroup π L ∧
          ∃ f : W → UniformGrowthFrechetSpace hsmooth hcalc rho π σ hN hrho R L,
            let D' : Set W := {s | e s.val ∈ D}
            IsMeromorphicOn 𝓘(ℂ, Fin n → ℂ) f D' ∧
              ∀ s ∈ D', UniformGrowthFrechetSpace.toFun hsmooth hcalc rho π σ hN hrho R L (f s) =
                c (e s.val))
    (obsv : (E → ℂ) → ℂ)
    (hobs : ∀ (R : ℝ) (L : Subgroup E),
      ∃ ℓ : UniformGrowthFrechetSpace hsmooth hcalc rho π σ hN hrho R L →L[ℂ] ℂ,
        ∀ f, ℓ f = obsv (UniformGrowthFrechetSpace.toFun hsmooth hcalc rho π σ hN hrho R L f)) :
    IsMeromorphicInCoordinatesOn (fun lam => obsv (c lam)) D := by
  refine ⟨inferInstance, fun n e => ?_⟩
  obtain ⟨hDo, hDd⟩ := isOpen_dense_preimage_of_frechetGerms e (hgerm n e)
  obtain ⟨hloc, hd⟩ := hasLocalDenominators_observation_of_frechetGerms e (hgerm n e) obsv hobs hDo
  exact isMeromorphicOn_of_hasLocalDenominators hDo hDd hloc hd

omit [IsTopologicalGroup E] in
/-- The value of a family with local meromorphic germs in spaces of uniform moderate growth, at
a point of the domain of holomorphy, lies in one of these spaces. -/
theorem exists_value_of_frechetGerms [FiniteDimensional ℂ X] {c : X → E → ℂ} {D : Set X}
    (hgerm : ∀ (n : ℕ) (e : (Fin n → ℂ) ≃ₗ[ℂ] X) (s₀ : Fin n → ℂ),
      ∃ W : TopologicalSpace.Opens (Fin n → ℂ), s₀ ∈ W ∧
        ∃ (R : ℝ) (L : Subgroup E), IsFiniteLevelSubgroup π L ∧
          ∃ f : W → UniformGrowthFrechetSpace hsmooth hcalc rho π σ hN hrho R L,
            let D' : Set W := {s | e s.val ∈ D}
            IsMeromorphicOn 𝓘(ℂ, Fin n → ℂ) f D' ∧
              ∀ s ∈ D', UniformGrowthFrechetSpace.toFun hsmooth hcalc rho π σ hN hrho R L (f s) =
                c (e s.val))
    {lam : X} (hlam : lam ∈ D) :
    ∃ (R : ℝ) (L : Subgroup E), IsFiniteLevelSubgroup π L ∧
      ∃ w : UniformGrowthFrechetSpace hsmooth hcalc rho π σ hN hrho R L,
        UniformGrowthFrechetSpace.toFun hsmooth hcalc rho π σ hN hrho R L w = c lam := by
  let e := (Module.finBasis ℂ X).equivFun.symm
  obtain ⟨W, hs, R, L, hL, f, -, hfeq⟩ := hgerm _ e (e.symm lam)
  refine ⟨R, L, hL, f ⟨_, hs⟩, ?_⟩
  have h := hfeq ⟨_, hs⟩ (show e (e.symm lam) ∈ D by rw [LinearEquiv.apply_symm_apply]; exact hlam)
  simpa only [LinearEquiv.apply_symm_apply] using h

/-- **Transfer of Fréchet germs.** If an operation has a continuation with local meromorphic
germs in spaces of uniform moderate growth, then every continuation of the same operation has
such germs, with its own domain of holomorphy. -/
theorem frechetGerms_of_isCoverMeromorphicContinuationOn {regular : ℝ → X → Prop}
    (hmono : ∀ {R R' : ℝ} {x : X}, R ≤ R' → regular R' x → regular R x)
    (hopen : ∀ (R : ℝ) (n : ℕ) (e : (Fin n → ℂ) ≃ₗ[ℂ] X), IsOpen {s | regular R (e s)})
    (hne : ∀ (R : ℝ) (n : ℕ) (e : (Fin n → ℂ) ≃ₗ[ℂ] X), {s | regular R (e s)}.Nonempty)
    (hπ : IsFiniteCentralCovering π) {original c₁ c₂ : X → E → ℂ} {D₁ D₂ : Set X}
    (h₁ : IsCoverMeromorphicContinuationOn regular original c₁ D₁)
    (hgerm₁ : ∀ (n : ℕ) (e : (Fin n → ℂ) ≃ₗ[ℂ] X) (s₀ : Fin n → ℂ),
      ∃ W : TopologicalSpace.Opens (Fin n → ℂ), s₀ ∈ W ∧
        ∃ (R : ℝ) (L : Subgroup E), IsFiniteLevelSubgroup π L ∧
          ∃ f : W → UniformGrowthFrechetSpace hsmooth hcalc rho π σ hN hrho R L,
            let D' : Set W := {s | e s.val ∈ D₁}
            IsMeromorphicOn 𝓘(ℂ, Fin n → ℂ) f D' ∧
              ∀ s ∈ D', UniformGrowthFrechetSpace.toFun hsmooth hcalc rho π σ hN hrho R L (f s) =
                c₁ (e s.val))
    (h₂ : IsCoverMeromorphicContinuationOn regular original c₂ D₂) :
    ∀ (n : ℕ) (e : (Fin n → ℂ) ≃ₗ[ℂ] X) (s₀ : Fin n → ℂ),
      ∃ W : TopologicalSpace.Opens (Fin n → ℂ), s₀ ∈ W ∧
        ∃ (R : ℝ) (L : Subgroup E), IsFiniteLevelSubgroup π L ∧
          ∃ f : W → UniformGrowthFrechetSpace hsmooth hcalc rho π σ hN hrho R L,
            let D' : Set W := {s | e s.val ∈ D₂}
            IsMeromorphicOn 𝓘(ℂ, Fin n → ℂ) f D' ∧
              ∀ s ∈ D', UniformGrowthFrechetSpace.toFun hsmooth hcalc rho π σ hN hrho R L (f s) =
                c₂ (e s.val) := by
  intro n e s₀
  obtain ⟨W, hs₀, R, L, hL, f, hf, hfeq⟩ := hgerm₁ n e s₀
  let obs : E → UniformGrowthFrechetSpace hsmooth hcalc rho π σ hN hrho R L →L[ℂ] ℂ :=
    fun y => UniformGrowthFrechetSpace.evalCLM hsmooth hcalc rho π σ hN hrho R L y
  have hsep : ∀ w : UniformGrowthFrechetSpace hsmooth hcalc rho π σ hN hrho R L,
      (∀ y, obs y w = 0) → w = 0 := fun w hw => by
    apply UniformGrowthFrechetSpace.toFun_injective hsmooth hcalc rho π σ hN hrho R L
    funext y
    have := hw y
    simp only [obs, UniformGrowthFrechetSpace.evalCLM_apply] at this
    rw [this]
    rfl
  have hmer₂ : ∀ y : E, IsMeromorphicOn 𝓘(ℂ, Fin n → ℂ) ((fun lam => c₂ lam y) ∘ e) (e ⁻¹' D₂) :=
    fun y => (h₂.1 y).2 n e
  obtain ⟨hΩo, hΩd, -, -⟩ := hmer₂ 1
  obtain ⟨f', hf', hf'obs, -⟩ :=
    Langlands.Analysis.IsMeromorphicOn.exists_isMeromorphicOn_of_observations
      (coverUniformGrowthTaylor F G E hsmooth hcalc rho hN hrho π σ R L hπ hL) obs hsep hf
      hΩo hΩd (Φ := fun s y => c₂ (e s) y)
      (fun y => differentiableOn_of_isHolomorphicOn (hmer₂ y).2.2.1)
      (fun t ht ht₂ y => by
        simp only [obs, UniformGrowthFrechetSpace.evalCLM_apply]
        rw [hfeq t ht]
        exact congrFun (IsCoverMeromorphicContinuationOn.eq_of_mem (regular := regular)
          (fun hRR' h => hmono hRR' h) hopen hne h₁ h₂ (x := e (t : Fin n → ℂ)) ht ht₂) y)
  refine ⟨W, hs₀, R, L, hL, f', hf', fun s hs => funext fun y => ?_⟩
  have := hf'obs s hs y
  simpa only [obs, UniformGrowthFrechetSpace.evalCLM_apply] using this

/-- A compact right average of a continuation with local meromorphic germs in spaces of uniform
moderate growth is a continuation of any operation that agrees with the average of the original
operation in a sufficiently regular region. -/
theorem IsCoverMeromorphicContinuationOn.compactAverage_of_frechetGerms [LocallyOfFiniteType G.X.hom]
    {regular : ℝ → X → Prop}
    (hmono : ∀ {R R' : ℝ} {x : X}, R ≤ R' → regular R' x → regular R x)
    (hπ : IsFiniteCentralCovering π) {original original' c : X → E → ℂ} {D : Set X}
    (h : IsCoverMeromorphicContinuationOn regular original c D)
    (hgerm : ∀ (n : ℕ) (e : (Fin n → ℂ) ≃ₗ[ℂ] X) (s₀ : Fin n → ℂ),
      ∃ W : TopologicalSpace.Opens (Fin n → ℂ), s₀ ∈ W ∧
        ∃ (R : ℝ) (L : Subgroup E), IsFiniteLevelSubgroup π L ∧
          ∃ f : W → UniformGrowthFrechetSpace hsmooth hcalc rho π σ hN hrho R L,
            let D' : Set W := {s | e s.val ∈ D}
            IsMeromorphicOn 𝓘(ℂ, Fin n → ℂ) f D' ∧
              ∀ s ∈ D', UniformGrowthFrechetSpace.toFun hsmooth hcalc rho π σ hN hrho R L (f s) =
                c (e s.val))
    (B : Subgroup E) [CompactSpace B] [MeasurableSpace B] [BorelSpace B]
    (ν : Measure B) [IsFiniteMeasure ν] (a : C(B, ℂ))
    (hF : ∃ R : ℝ, ∀ lam, regular R lam →
      coverRightCompactKernelAverage B ν a (original lam) = original' lam) :
    IsCoverMeromorphicContinuationOn regular original'
      (fun lam => coverRightCompactKernelAverage B ν a (c lam)) D := by
  have : FiniteDimensional ℂ X := (h.1 1).1
  obtain ⟨R₀, hR₀⟩ := h.2
  obtain ⟨R, hR⟩ := hF
  refine ⟨fun g => isMeromorphicInCoordinatesOn_observation_of_frechetGerms σ hsmooth hcalc rho hN
    hrho hgerm (fun u => coverRightCompactKernelAverage B ν a u g)
    (fun R L => exists_compactAverageCLM σ hsmooth hcalc rho hN hrho R L B hπ ν a g),
    max R₀ R, fun lam hlam => ?_⟩
  show coverRightCompactKernelAverage B ν a (c lam) = _
  rw [hR₀ lam (hmono (le_max_left _ _) hlam)]
  exact hR lam (hmono (le_max_right _ _) hlam)

end Germs

section Expansion

variable {X : Type*} [AddCommGroup X] [Module ℂ X] {E : Type v}

/-- Evaluations at points span the dual of a finite-dimensional space of functions: every
linear form is a finite linear combination of point evaluations. -/
theorem exists_finsupp_eval_eq (T : Submodule ℂ (E → ℂ)) [FiniteDimensional ℂ T]
    (f : Module.Dual ℂ T) :
    ∃ c : E →₀ ℂ, ∀ t : T, f t = ∑ g ∈ c.support, (t : E → ℂ) g * c g := by
  classical
  let ev : E → Module.Dual ℂ T := fun g => (LinearMap.proj g).comp T.subtype
  let W : Submodule ℂ (Module.Dual ℂ T) := Submodule.span ℂ (Set.range ev)
  have hW : W = ⊤ := by
    have h0 : W.dualCoannihilator = ⊥ := by
      rw [eq_bot_iff]
      intro t ht
      rw [Submodule.mem_dualCoannihilator] at ht
      have h : (t : E → ℂ) = 0 := funext fun g => ht (ev g) (Submodule.subset_span ⟨g, rfl⟩)
      rw [Submodule.mem_bot]
      exact Subtype.ext h
    rw [← Subspace.dualCoannihilator_dualAnnihilator_eq (W := W), h0,
      Submodule.dualAnnihilator_bot]
  have hf : f ∈ W := hW ▸ Submodule.mem_top
  obtain ⟨c, hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hf
  refine ⟨c, fun t => ?_⟩
  rw [← hc, Finsupp.sum, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun g _ => ?_
  simp only [LinearMap.smul_apply, smul_eq_mul, ev, LinearMap.coe_comp, Function.comp_apply,
    Submodule.coe_subtype, LinearMap.coe_proj, Function.eval]
  ring

/-- **Expansion in independent values.** Let `cont` be a continuation of a family `v` of
functions whose values in a sufficiently regular region lie in the span of a set `S₀` of
functions, the span being finite-dimensional. Then there are finitely many elements `u j` of
`S₀`, linearly independent (they form a basis of the span, chosen inside `S₀`), and coefficients
`coeff j`, meromorphic in coordinates with the domain of `cont`, such that
`v = ∑ j, coeff j • u j` in a regular region and `cont = ∑ j, coeff j • u j` on the domain. The
conclusion records the linear independence of `u` together with the expansion. -/
theorem exists_independent_expansion_of_continuation [FiniteDimensional ℂ X]
    {regular : ℝ → X → Prop}
    (hmono : ∀ {R R' : ℝ} {x : X}, R ≤ R' → regular R' x → regular R x)
    (hopen : ∀ (R : ℝ) (n : ℕ) (e : (Fin n → ℂ) ≃ₗ[ℂ] X), IsOpen {s | regular R (e s)})
    (hne : ∀ (R : ℝ) (n : ℕ) (e : (Fin n → ℂ) ≃ₗ[ℂ] X), {s | regular R (e s)}.Nonempty)
    {v cont : X → E → ℂ} {D : Set X} (hD : IsOpenDenseInCoordinates D)
    (hcont : IsCoverMeromorphicContinuationOn regular v cont D)
    (S₀ : Set (E → ℂ)) [FiniteDimensional ℂ (Submodule.span ℂ S₀)] {R₁ : ℝ}
    (hT : ∀ lam, regular R₁ lam → v lam ∈ Submodule.span ℂ S₀) :
    ∃ (k : ℕ) (u : Fin k → E → ℂ) (coeff : Fin k → X → ℂ),
      LinearIndependent ℂ u ∧ (∀ j, u j ∈ S₀) ∧
      (∀ j, IsMeromorphicInCoordinatesOn (coeff j) D) ∧
      (∃ R : ℝ, ∀ lam, regular R lam → ∀ g, v lam g = ∑ j, coeff j lam * u j g) ∧
      ∀ lam ∈ D, cont lam = ∑ j, coeff j lam • u j := by
  classical
  let T := Submodule.span ℂ S₀
  obtain ⟨b, hbS, hbspan, hbli⟩ := exists_linearIndependent ℂ S₀
  have hbT : ∀ x ∈ b, x ∈ T := fun x hx => Submodule.subset_span (hbS hx)
  let b' : b → T := fun x => ⟨x, hbT x x.2⟩
  have hli' : LinearIndependent ℂ b' := LinearIndependent.of_comp T.subtype hbli
  have : Finite b := hli'.finite
  obtain ⟨k, ⟨ε⟩⟩ := Finite.exists_equiv_fin b
  let u : Fin k → E → ℂ := fun j => (ε.symm j : E → ℂ)
  let bT : Fin k → T := fun j => b' (ε.symm j)
  have hliT : LinearIndependent ℂ bT := hli'.comp _ ε.symm.injective
  have hliu : LinearIndependent ℂ u := hbli.comp _ ε.symm.injective
  have hrange : Set.range u = b := by
    ext x
    constructor
    · rintro ⟨j, rfl⟩
      exact (ε.symm j).2
    · intro hx
      exact ⟨ε ⟨x, hx⟩, by simp only [u, Equiv.symm_apply_apply]⟩
  have hcard : Fintype.card (Fin k) = Module.finrank ℂ T := by
    rw [← finrank_span_eq_card hliu, hrange, hbspan]
  have hspT : ⊤ ≤ Submodule.span ℂ (Set.range bT) :=
    (Submodule.eq_top_of_finrank_eq ((finrank_span_eq_card hliT).trans hcard)).ge
  let β := Module.Basis.mk hliT hspT
  choose cf hcf using fun j => exists_finsupp_eval_eq T (β.coord j)
  let coeff : Fin k → X → ℂ := fun j lam => ∑ g ∈ (cf j).support, cont lam g * cf j g
  have hcoeff : ∀ j, IsMeromorphicInCoordinatesOn (coeff j) D := fun j =>
    isMeromorphicInCoordinatesOn_sum' _ hD fun g _ => (hcont.1 g).mul_const' hD _
  have hexp : ∀ t : T, (t : E → ℂ) = ∑ j, β.coord j t • u j := by
    intro t
    conv_lhs => rw [← β.sum_repr t]
    rw [Submodule.coe_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Submodule.coe_smul, Module.Basis.mk_apply, Module.Basis.coord_apply]
  obtain ⟨R₀, hR₀⟩ := hcont.2
  have hreg : ∀ lam, regular (max R₀ R₁) lam → v lam = ∑ j, coeff j lam • u j := by
    intro lam hlam
    have hc : cont lam = v lam := hR₀ lam (hmono (le_max_left _ _) hlam)
    have hvT := hT lam (hmono (le_max_right _ _) hlam)
    have h := hexp ⟨v lam, hvT⟩
    refine h.trans (Finset.sum_congr rfl fun j _ => ?_)
    congr 1
    rw [hcf j]
    simp only [coeff, hc]
  refine ⟨k, u, coeff, hliu, fun j => hbS (ε.symm j).2, hcoeff,
    ⟨max R₀ R₁, fun lam hlam g => ?_⟩, fun lam hlam => ?_⟩
  · rw [hreg lam hlam, Finset.sum_apply]
    rfl
  · have h' : IsCoverMeromorphicContinuationOn regular v
        (fun lam => ∑ j, coeff j lam • u j) D := by
      refine ⟨fun g => ?_, max R₀ R₁, fun lam hlam => (hreg lam hlam).symm⟩
      have := isMeromorphicInCoordinatesOn_sum' Finset.univ hD
        fun j _ => (hcoeff j).mul_const' hD (u j g)
      refine this.congr_mono hD subset_rfl fun lam _ => ?_
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    exact IsCoverMeromorphicContinuationOn.eq_of_mem (regular := regular)
      (fun hRR' h => hmono hRR' h) hopen hne hcont h' hlam hlam

end Expansion

section KFinite

variable {F : Type u} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffine G.X.left] {E : Type v} [Group E] [TopologicalSpace E]

/-- Finiteness under the preimage of a subgroup of the archimedean points passes to linear
combinations: the right translates of a linear combination lie in the sum of the spans of the
right translates of its terms. -/
theorem isInfiniteSubgroupFinite_of_mem_span (π : E →* AdelicGroupPoints F G)
    (Kinf : Subgroup (InfiniteAdelicGroupPoints F G)) {S : Set (E → ℂ)}
    (hS : ∀ ψ ∈ S, IsInfiniteSubgroupFinite π Kinf ψ) {f : E → ℂ}
    (hf : f ∈ Submodule.span ℂ S) : IsInfiniteSubgroupFinite π Kinf f := by
  let T : (E → ℂ) → Submodule ℂ (E → ℂ) := fun f => Submodule.span ℂ
    (Set.range fun k : infiniteSubgroupPreimage π Kinf => fun e : E => f (e * k))
  suffices h : ∀ f ∈ Submodule.span ℂ S, FiniteDimensional ℂ (T f) from h f hf
  intro f hf
  induction hf using Submodule.span_induction with
  | mem x hx => exact hS x hx
  | zero =>
    have h : T 0 ≤ ⊥ := Submodule.span_le.mpr (by
      rintro _ ⟨k, rfl⟩
      exact (Submodule.mem_bot ℂ).mpr rfl)
    exact Submodule.finiteDimensional_of_le h
  | add x y _ _ hx hy =>
    have : FiniteDimensional ℂ (T x) := hx
    have : FiniteDimensional ℂ (T y) := hy
    have h : T (x + y) ≤ T x ⊔ T y := Submodule.span_le.mpr (by
      rintro _ ⟨k, rfl⟩
      exact Submodule.add_mem_sup (Submodule.subset_span ⟨k, rfl⟩)
        (Submodule.subset_span ⟨k, rfl⟩))
    exact Submodule.finiteDimensional_of_le h
  | smul z x _ hx =>
    have : FiniteDimensional ℂ (T x) := hx
    have h : T (z • x) ≤ T x := Submodule.span_le.mpr (by
      rintro _ ⟨k, rfl⟩
      exact Submodule.smul_mem _ z (Submodule.subset_span ⟨k, rfl⟩))
    exact Submodule.finiteDimensional_of_le h

end KFinite

section Closure

variable {X : Type*} [AddCommGroup X] [Module ℂ X] {E : Type v}

/-- **Values in a finite-dimensional space.** Let `v` be a family of functions, continuous in
linear coordinates (for the topology of pointwise convergence) on an open region, whose values at
the points of the region in a set `D` that is open and dense in coordinates lie in a
finite-dimensional space `V` of functions. Then all its values on the region lie in `V`, since
`V` is closed. -/
theorem mem_of_continuousOn_of_dense [FiniteDimensional ℂ X] {regular : X → Prop}
    (hopen : ∀ (n : ℕ) (e : (Fin n → ℂ) ≃ₗ[ℂ] X), IsOpen {s | regular (e s)})
    {v : X → E → ℂ}
    (hcont : ∀ (n : ℕ) (e : (Fin n → ℂ) ≃ₗ[ℂ] X) (x : E),
      ContinuousOn (fun s => v (e s) x) {s | regular (e s)})
    {D : Set X} (hD : IsOpenDenseInCoordinates D) (V : Submodule ℂ (E → ℂ))
    [FiniteDimensional ℂ V] (hV : ∀ lam, regular lam → lam ∈ D → v lam ∈ V) {lam : X}
    (hlam : regular lam) : v lam ∈ V := by
  let e := (Module.finBasis ℂ X).equivFun.symm
  let Ω : Set (Fin (Module.finrank ℂ X) → ℂ) := {s | regular (e s)}
  have hc : ContinuousOn (fun s => v (e s)) Ω := continuousOn_pi.mpr fun x => hcont _ e x
  have hs₀ : e.symm lam ∈ Ω := by
    show regular (e (e.symm lam))
    rw [LinearEquiv.apply_symm_apply]
    exact hlam
  have hcl : e.symm lam ∈ closure (Ω ∩ e ⁻¹' D) :=
    (hD _ e).2.open_subset_closure_inter (hopen _ e) hs₀
  have h := ((hc _ hs₀).mono inter_subset_left).mem_closure_image hcl
  have hsub : (fun s => v (e s)) '' (Ω ∩ e ⁻¹' D) ⊆ (V : Set (E → ℂ)) := by
    rintro _ ⟨s, ⟨hs, hsD⟩, rfl⟩
    exact hV _ hs hsD
  have h' := closure_mono hsub h
  rw [V.closed_of_finiteDimensional.closure_eq] at h'
  have h'' : v (e (e.symm lam)) ∈ V := h'
  rwa [LinearEquiv.apply_symm_apply] at h''

end Closure

section Linearity

variable {F : Type u} [Field F] [NumberField F]
  {G P M U : GroupScheme (Spec (CommRingCat.of F))}
  {A : CommGroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom] [IsAffine P.X.left]
  {p : P ⟶ G} [IsClosedImmersion p.hom.hom.left] {iU : U ⟶ P} {l : M ⟶ P}
  {a : A.toGrp ⟶ M} (r : ParabolicRootPresentation p l a)
  [Mono r.data.i.hom.hom.left] [Fintype (relativeWeylGroup r.data.i)]
  [Mono (CommGroupScheme.groupHom r.data.f).hom.hom.left]
  (hA : IsSplitTorus A.toGrp) (hT : IsSplitTorus r.data.T.toGrp)
  (hG : IsConnectedReductive G) (hU : LeviSubgroup.IsGeometricUnipotentRadical iU)
  {E : Type v} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
  {π : E →* AdelicGroupPoints F G} {σ : rationalSubgroup F G →* E}
  {jU : parabolicUnipotentImage F p iU →* E} (hπ : IsFiniteCentralCovering π)
  (hσ : IsRationalLift π σ) (hjU : IsUnipotentLift π σ (parabolicUnipotentImage F p iU) jU)
  {K : Subgroup (AdelicGroupPoints F G)} (hK : IsIwasawaCompact p K) {N : ℕ}
  (rho : MatrixRepresentation G (Fin N))

include hG hU hπ hσ hjU in
/-- In a regular region depending on `φ`, the terms of the Eisenstein series of `φ` are
summable at every point of the covering. -/
theorem exists_regular_summable_parameterTwist {φ : E → ℂ}
    (hφinv : IsLeftInvariantUnder (parabolicCoverSubgroup σ iU l jU) φ)
    (hφgrowth : HasModerateGrowth rho π φ) :
    ∃ R : ℝ, ∀ lam, r.IsRegularParameter hA hT R lam → ∀ x : E,
      Summable fun q : ParabolicRationalCosets F p => parameterTwist hK π φ lam (σ q.out * x) := by
  obtain ⟨R, hR⟩ := coverEisensteinAbsoluteConvergence F G P M U A p iU l a r hA hT hG hU
    E π σ jU hπ hσ hjU K hK rho φ hφinv hφgrowth
  refine ⟨R, fun lam hlam x => ?_⟩
  obtain ⟨n, ⟨e⟩⟩ := exists_complexParameterEquiv hG r.isCompatible.parabolic
  obtain ⟨b, hb, hmajorant⟩ := hR {x} isCompact_singleton n e {e.symm lam} isCompact_singleton
    (by
      rintro s rfl
      simpa only [LinearEquiv.apply_symm_apply] using hlam)
  refine Summable.of_norm_bounded hb fun q => ?_
  simpa only [LinearEquiv.apply_symm_apply] using hmajorant q x rfl (e.symm lam) rfl

include hG hU hπ hσ hjU in
/-- **Linearity of the regular Eisenstein series.** For finitely many functions, in one regular
region the Eisenstein series of a linear combination is the linear combination of their
Eisenstein series. -/
theorem exists_regular_eisensteinSeries_sum {k : ℕ} {u : Fin k → E → ℂ}
    (hinv : ∀ j, IsLeftInvariantUnder (parabolicCoverSubgroup σ iU l jU) (u j))
    (hgrowth : ∀ j, HasModerateGrowth rho π (u j)) :
    ∃ R : ℝ, ∀ lam, r.IsRegularParameter hA hT R lam → ∀ (c : Fin k → ℂ) (x : E),
      eisensteinSeries hK π σ (fun g => ∑ j, c j * u j g) lam x =
        ∑ j, c j * eisensteinSeries hK π σ (u j) lam x := by
  choose R hR using fun j =>
    exists_regular_summable_parameterTwist r hA hT hG hU hπ hσ hjU hK rho (hinv j) (hgrowth j)
  refine ⟨∑ j, |R j|, fun lam hlam c x => ?_⟩
  have hreg : ∀ j, r.IsRegularParameter hA hT (R j) lam := fun j α hα =>
    ((le_abs_self _).trans (Finset.single_le_sum (fun i _ => abs_nonneg (R i))
      (Finset.mem_univ j))).trans_lt (hlam α hα)
  unfold eisensteinSeries
  have hterm : ∀ q : ParabolicRationalCosets F p,
      parameterTwist hK π (fun g => ∑ j, c j * u j g) lam (σ q.out * x) =
        ∑ j, c j * parameterTwist hK π (u j) lam (σ q.out * x) := by
    intro q
    simp only [parameterTwist, Finset.sum_mul, mul_assoc]
  rw [tsum_congr hterm, Summable.tsum_finsetSum fun j _ => (hR j lam (hreg j) x).mul_left (c j)]
  simp only [tsum_mul_left]

end Linearity

section FunctionalEquation

variable {F : Type u} [Field F] [NumberField F]
  {G P M U Q M' V : GroupScheme (Spec (CommRingCat.of F))}
  {A A' : CommGroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom] [IsAffine P.X.left]
  [LocallyOfFiniteType P.X.hom] [IsAffine Q.X.left] [LocallyOfFiniteType Q.X.hom]
  [IsAffine V.X.left]
  {p : P ⟶ G} [IsClosedImmersion p.hom.hom.left] {iU : U ⟶ P} {l : M ⟶ P}
  {a : A.toGrp ⟶ M} (r : ParabolicRootPresentation p l a)
  [Mono r.data.i.hom.hom.left] [Fintype (relativeWeylGroup r.data.i)]
  [Mono (CommGroupScheme.groupHom r.data.f).hom.hom.left]
  (hA : IsSplitTorus A.toGrp) (hT : IsSplitTorus r.data.T.toGrp)
  {q : Q ⟶ G} [IsClosedImmersion q.hom.hom.left] {iV : V ⟶ Q} {l' : M' ⟶ Q}
  [IsClosedImmersion (iV ≫ q).hom.hom.left]
  {a' : A'.toGrp ⟶ M'} (r' : ParabolicRootPresentation q l' a')
  [Mono r'.data.i.hom.hom.left] [Fintype (relativeWeylGroup r'.data.i)]
  [Mono (CommGroupScheme.groupHom r'.data.f).hom.hom.left]
  (hA' : IsSplitTorus A'.toGrp) (hT' : IsSplitTorus r'.data.T.toGrp)
  {w : Over.mk (𝟙 (Spec (CommRingCat.of F))) ⟶ G.X} {c : M' ⟶ M} (π' : Q ⟶ M')
  (hG : IsConnectedReductive G) (hU : LeviSubgroup.IsGeometricUnipotentRadical iU)
  (hV : LeviSubgroup.IsGeometricUnipotentRadical iV)
  (hmul : IsIso (subgroupMultiplication l' iV)) (hl' : l' ≫ π' = 𝟙 M')
  (hw : IsWeylConjugation p l q l' w c)
  {E : Type v} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
  {π : E →* AdelicGroupPoints F G} {σ : rationalSubgroup F G →* E}
  {jU : parabolicUnipotentImage F p iU →* E} {jV : parabolicUnipotentImage F q iV →* E}
  (hπ : IsFiniteCentralCovering π) (hσ : IsRationalLift π σ)
  (hjU : IsUnipotentLift π σ (parabolicUnipotentImage F p iU) jU)
  (hjV : IsUnipotentLift π σ (parabolicUnipotentImage F q iV) jV)
  {K : Subgroup (AdelicGroupPoints F G)} (hK : IsIwasawaCompact p K)
  (hK' : IsIwasawaCompact q K) (hmax : IsMaximalCompactSubgroup F G K)
  {d N : ℕ} (hsmooth : SmoothOfRelativeDimension d G.X.hom)
  (hcalc : AdelicDifferentialCommutator F G hsmooth)
  (rho : MatrixRepresentation G (Fin N)) (hN : 0 < N) (hrho : IsClosedSubgroup rho)

include r hA hT r' hA' hT' hG hU hV hmul hl' hw hπ hσ hjU hjV hmax in
/-- **Smooth torus functional equation.** Suppose that the Eisenstein series and the intertwining
operator of every smooth torus section, and the Eisenstein series of every smooth torus section
for the target parabolic, have continuations with local meromorphic germs in spaces of uniform
moderate growth, and that the compact-finite torus sections have intertwining continuations with
one common domain of holomorphy and values among the smooth torus sections for `(H', χ')`. Then
the `K_∞`-finite functional equation and the `K_∞`-finite intertwining continuation imply the
functional equation for the smooth torus sections, for every choice of continuations. -/
theorem coverSmoothTorus_functionalEquation
    (hKfFE : CoverEisensteinFunctionalEquationStatement.{u, v})
    (hKfM : CoverIntertwiningMeromorphicContinuationStatement.{u, v})
    (H : Subgroup E) (χ : H →* ℂˣ) (H' : Subgroup E) (χ' : H' →* ℂˣ)
    (hgermP : ∀ φ ∈ coverSmoothTorusSections hsmooth hcalc rho π
        (parabolicCoverSubgroup σ iU l jU) hK H χ,
      ∃ (c₁ : ComplexCharacterParameter F P → E → ℂ) (D₁ : Set (ComplexCharacterParameter F P)),
        IsCoverMeromorphicContinuationOn (r.IsRegularParameter hA hT)
          (eisensteinSeries hK π σ φ) c₁ D₁ ∧
        ∀ (n : ℕ) (e : (Fin n → ℂ) ≃ₗ[ℂ] ComplexCharacterParameter F P) (s₀ : Fin n → ℂ),
          ∃ W : TopologicalSpace.Opens (Fin n → ℂ), s₀ ∈ W ∧
            ∃ (R : ℝ) (L : Subgroup E), IsFiniteLevelSubgroup π L ∧
              ∃ f : W → UniformGrowthFrechetSpace hsmooth hcalc rho π σ hN hrho R L,
                let D' : Set W := {s | e s.val ∈ D₁}
                IsMeromorphicOn 𝓘(ℂ, Fin n → ℂ) f D' ∧
                  ∀ s ∈ D', UniformGrowthFrechetSpace.toFun hsmooth hcalc rho π σ hN hrho R L
                    (f s) = c₁ (e s.val))
    (hgermM : ∀ φ ∈ coverSmoothTorusSections hsmooth hcalc rho π
        (parabolicCoverSubgroup σ iU l jU) hK H χ,
      ∃ (c₁ : ComplexCharacterParameter F P → E → ℂ) (D₁ : Set (ComplexCharacterParameter F P)),
        IsCoverMeromorphicContinuationOn (r.IsRegularParameter hA hT)
          (intertwiningOperator hK hK' π σ iU l iV jV c π' w φ) c₁ D₁ ∧
        ∀ (n : ℕ) (e : (Fin n → ℂ) ≃ₗ[ℂ] ComplexCharacterParameter F P) (s₀ : Fin n → ℂ),
          ∃ W : TopologicalSpace.Opens (Fin n → ℂ), s₀ ∈ W ∧
            ∃ (R : ℝ) (L : Subgroup E), IsFiniteLevelSubgroup π L ∧
              ∃ f : W → UniformGrowthFrechetSpace hsmooth hcalc rho π
                  (1 : rationalSubgroup F G →* E) hN hrho R L,
                let D' : Set W := {s | e s.val ∈ D₁}
                IsMeromorphicOn 𝓘(ℂ, Fin n → ℂ) f D' ∧
                  ∀ s ∈ D', UniformGrowthFrechetSpace.toFun hsmooth hcalc rho π
                    (1 : rationalSubgroup F G →* E) hN hrho R L (f s) = c₁ (e s.val))
    (hgermQ : ∀ ψ ∈ coverSmoothTorusSections hsmooth hcalc rho π
        (parabolicCoverSubgroup σ iV l' jV) hK' H' χ',
      ∃ (c₁ : ComplexCharacterParameter F Q → E → ℂ) (D₁ : Set (ComplexCharacterParameter F Q)),
        IsCoverMeromorphicContinuationOn (r'.IsRegularParameter hA' hT')
          (eisensteinSeries hK' π σ ψ) c₁ D₁ ∧
        ∀ (n : ℕ) (e : (Fin n → ℂ) ≃ₗ[ℂ] ComplexCharacterParameter F Q) (s₀ : Fin n → ℂ),
          ∃ W : TopologicalSpace.Opens (Fin n → ℂ), s₀ ∈ W ∧
            ∃ (R : ℝ) (L : Subgroup E), IsFiniteLevelSubgroup π L ∧
              ∃ f : W → UniformGrowthFrechetSpace hsmooth hcalc rho π σ hN hrho R L,
                let D' : Set W := {s | e s.val ∈ D₁}
                IsMeromorphicOn 𝓘(ℂ, Fin n → ℂ) f D' ∧
                  ∀ s ∈ D', UniformGrowthFrechetSpace.toFun hsmooth hcalc rho π σ hN hrho R L
                    (f s) = c₁ (e s.val))
    (hcd : CoverSmoothIntertwiningMeromorphicContinuationFor
      (coverCompactFiniteTorusSections hsmooth hcalc rho π
        (parabolicCoverSubgroup σ iU l jU) hK H χ)
      (coverSmoothTorusSections hsmooth hcalc rho π (parabolicCoverSubgroup σ iV l' jV) hK' H' χ')
      (r.IsRegularParameter hA hT) (intertwiningOperator hK hK' π σ iU l iV jV c π' w)) :
    CoverSmoothEisensteinFunctionalEquationFor
      (coverSmoothTorusSections hsmooth hcalc rho π (parabolicCoverSubgroup σ iU l jU) hK H χ)
      (coverSmoothTorusSections hsmooth hcalc rho π (parabolicCoverSubgroup σ iV l' jV) hK' H' χ')
      (r.IsRegularParameter hA hT) (r'.IsRegularParameter hA' hT') (eisensteinSeries hK π σ)
      (intertwiningOperator hK hK' π σ iU l iV jV c π' w) (eisensteinSeries hK' π σ)
      (weylParameter l c π') := by
  classical
  intro φ hφ lam EP hEP M'' hM'' EQ hEQ
  obtain ⟨cP, DP, hcP, hlamP, rfl⟩ := hEP
  obtain ⟨⟨cM, DM, hcM, hlamM, rfl⟩, hM'S⟩ := hM''
  obtain ⟨cQ, DQ, hcQ, hwlam, rfl⟩ := hEQ
  have hP := hcP φ (Set.mem_singleton φ)
  have hM := hcM φ (Set.mem_singleton φ)
  have hQ := hcQ _ hM'S
  have hq : IsParabolicSubgroup q := r'.isCompatible.parabolic
  have hl'r : IsRationalLeviSubgroup l' := r'.isCompatible.levi
  have hmono : ∀ {R R' : ℝ} {x : ComplexCharacterParameter F P}, R ≤ R' →
      r.IsRegularParameter hA hT R' x → r.IsRegularParameter hA hT R x :=
    fun hRR' h α hα => hRR'.trans_lt (h α hα)
  have hmono' : ∀ {R R' : ℝ} {x : ComplexCharacterParameter F Q}, R ≤ R' →
      r'.IsRegularParameter hA' hT' R' x → r'.IsRegularParameter hA' hT' R x :=
    fun hRR' h α hα => hRR'.trans_lt (h α hα)
  have hDQ : IsOpenDenseInCoordinates DQ := (hQ.1 1).isOpenDenseInCoordinates
  -- local germs of the three given continuations
  obtain ⟨c₁, D₁, h₁, g₁⟩ := hgermP φ hφ
  have gP := frechetGerms_of_isCoverMeromorphicContinuationOn σ hsmooth hcalc rho hN hrho
    (regular := r.IsRegularParameter hA hT) hmono
    (fun R _ e => r.isOpen_regularParameter_inCoordinates hA hT R e)
    (fun R _ e => r.nonempty_regularParameter_inCoordinates hA hT R e) hπ h₁ g₁ hP
  obtain ⟨c₂, D₂', h₂', g₂⟩ := hgermM φ hφ
  have gM := frechetGerms_of_isCoverMeromorphicContinuationOn (1 : rationalSubgroup F G →* E)
    hsmooth hcalc rho hN hrho (regular := r.IsRegularParameter hA hT) hmono
    (fun R _ e => r.isOpen_regularParameter_inCoordinates hA hT R e)
    (fun R _ e => r.nonempty_regularParameter_inCoordinates hA hT R e) hπ h₂' g₂ hM
  obtain ⟨c₃, D₃, h₃, g₃⟩ := hgermQ _ hM'S
  have gQ := frechetGerms_of_isCoverMeromorphicContinuationOn σ hsmooth hcalc rho hN hrho
    (regular := r'.IsRegularParameter hA' hT') hmono'
    (fun R _ e => r'.isOpen_regularParameter_inCoordinates hA' hT' R e)
    (fun R _ e => r'.nonempty_regularParameter_inCoordinates hA' hT' R e) hπ h₃ g₃ hQ
  have : FiniteDimensional ℂ (ComplexCharacterParameter F P) := (hP.1 1).1
  have : FiniteDimensional ℂ (ComplexCharacterParameter F Q) := (hQ.1 1).1
  -- the two sides are continuous
  obtain ⟨RP, LP, -, wP, hwP⟩ := exists_value_of_frechetGerms σ hsmooth hcalc rho hN hrho gP hlamP
  obtain ⟨RQ', LQ, -, wQ, hwQ⟩ := exists_value_of_frechetGerms σ hsmooth hcalc rho hN hrho gQ hwlam
  have hEPc : Continuous (cP φ lam) := by
    rw [← hwP]
    exact wP.property.2.1
  have hEQc : Continuous (cQ (cM φ lam) (weylParameter l c π' lam)) := by
    rw [← hwQ]
    exact wQ.property.2.1
  -- The preimage of the archimedean maximal compact subgroup, with a Haar probability measure.
  let B := infiniteSubgroupPreimage π (K.comap (ofInfinite F G).toMonoidHom)
  have : T2Space E := hπ.t2Space
  have : CompactSpace B := isCompact_iff_compactSpace.mp
    (isCompact_infiniteSubgroupPreimage _ hπ hmax.isMaximalCompact_comap_ofInfinite.1)
  let : MeasurableSpace B := borel B
  have : BorelSpace B := ⟨rfl⟩
  let ν : Measure B := Measure.haarMeasure ⊤
  have : IsProbabilityMeasure ν :=
    ⟨by simpa using Measure.haarMeasure_self (K₀ := (⊤ : TopologicalSpace.PositiveCompacts B))⟩
  have hBK : ∀ k : B, π k ∈ K := by
    rintro ⟨k, y, hy, hyk⟩
    change π k ∈ K
    rw [← hyk]
    exact hy
  refine eq_of_continuous_of_forall_compactAverage_isotypicWeight_eq B ν hEPc hEQc fun i x => ?_
  let wt : C(B, ℂ) := Langlands.Archimedean.isotypicWeight i.2.1 i.2.2
  show coverRightCompactKernelAverage B ν wt (cP φ lam) x =
    coverRightCompactKernelAverage B ν wt (cQ (cM φ lam) (weylParameter l c π' lam)) x
  have hφc : Continuous φ := hφ.1.2.1.1
  have hφinv := hφ.1.1
  have hφgrowth := hφ.1.2.2.2
  let φA := coverRightCompactKernelAverage B ν wt φ
  have hφA : φA ∈ coverCompactFiniteTorusSections hsmooth hcalc rho π
      (parabolicCoverSubgroup σ iU l jU) hK H χ :=
    coverRightCompactKernelAverage_mem_coverCompactFiniteTorusSections hπ hsmooth hcalc hG rho _
      hK H χ ν i.2.1 i.2.2 hφ
  have hφAaut : IsCoverAutomorphicFunctionOn hsmooth hcalc π (parabolicCoverSubgroup σ iU l jU)
      (K.comap (ofInfinite F G).toMonoidHom) rho φA :=
    ⟨hφA.1.1.1, hφA.1.1.2.1, hφA.2, hφA.1.1.2.2.1, hφA.1.1.2.2.2⟩
  -- the averaged Eisenstein continuation
  obtain ⟨ReP, hReP, -⟩ := exists_regular_compactAverage_eisensteinSeries r hA hT hG hU hπ hσ hjU
    hK rho hφc hφinv hφgrowth
  have hPA : IsCoverMeromorphicContinuationOn (r.IsRegularParameter hA hT)
      (eisensteinSeries hK π σ φA) (fun lam => coverRightCompactKernelAverage B ν wt (cP φ lam))
      DP :=
    IsCoverMeromorphicContinuationOn.compactAverage_of_frechetGerms σ hsmooth hcalc rho hN hrho
      (regular := r.IsRegularParameter hA hT) hmono hπ hP gP B ν wt ⟨ReP, fun lam hlam => hReP lam hlam B ν hBK wt⟩
  -- the averaged intertwining continuation
  obtain ⟨ReM, hReM, -⟩ := exists_regular_compactAverage_intertwiningOperator r hA hT π' hG hU hq
    hV hmul hw hπ hσ hjU hjV hK hK' rho hφc hφinv hφgrowth
  have hMA : IsCoverMeromorphicContinuationOn (r.IsRegularParameter hA hT)
      (intertwiningOperator hK hK' π σ iU l iV jV c π' w φA)
      (fun lam => coverRightCompactKernelAverage B ν wt (cM φ lam)) DM :=
    IsCoverMeromorphicContinuationOn.compactAverage_of_frechetGerms
      (1 : rationalSubgroup F G →* E) hsmooth hcalc rho hN hrho
      (regular := r.IsRegularParameter hA hT) hmono hπ hM gM B ν wt
      ⟨ReM, fun lam hlam => hReM lam hlam B ν hBK wt⟩
  -- a finite expansion of the averaged intertwining continuation in sections for `(H', χ')`
  obtain ⟨kψ, ψ, coeffψ, Dψ, hψaut, -, Rψ, hRψ⟩ := hKfM F G P M U Q M' V A p iU l a r hA hT q iV
    l' π' w c hG hU hq hV hl'r hmul hl' hw E π σ jU jV hπ hσ hjU hjV K hK hK' rho hsmooth hcalc
    φA hmax hrho hφAaut
  obtain ⟨M₂, D₂, h₂⟩ := hcd
  obtain ⟨⟨h₂mer, R₂, hR₂⟩, h₂S⟩ := h₂ φA hφA
  have hφAc : Continuous φA := hφA.1.1.2.1.1
  obtain ⟨Rc, -, hRc⟩ := exists_regular_compactAverage_intertwiningOperator r hA hT π' hG hU hq
    hV hmul hw hπ hσ hjU hjV hK hK' rho hφAc hφA.1.1.1 hφA.1.1.2.2.2
  let R₁ := max (max Rψ R₂) Rc
  let S₀ : Set (E → ℂ) := {u | ∃ lam', r.IsRegularParameter hA hT R₁ lam' ∧ lam' ∈ D₂ ∧
    intertwiningOperator hK hK' π σ iU l iV jV c π' w φA lam' = u}
  have hψspan : ∀ lam', r.IsRegularParameter hA hT Rψ lam' →
      intertwiningOperator hK hK' π σ iU l iV jV c π' w φA lam' ∈
        Submodule.span ℂ (Set.range ψ) := by
    intro lam' hlam'
    have heq : intertwiningOperator hK hK' π σ iU l iV jV c π' w φA lam' =
        ∑ i, coeffψ i lam' • ψ i := funext fun g => by
      rw [hRψ lam' hlam' g, Finset.sum_apply]
      rfl
    rw [heq]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  have hS₀ψ : Submodule.span ℂ S₀ ≤ Submodule.span ℂ (Set.range ψ) :=
    Submodule.span_le.mpr (by
      rintro _ ⟨lam', hlam', -, rfl⟩
      exact hψspan lam' (hmono ((le_max_left _ _).trans (le_max_left _ _)) hlam'))
  have : FiniteDimensional ℂ (Submodule.span ℂ (Set.range ψ)) :=
    FiniteDimensional.span_of_finite ℂ (Set.finite_range ψ)
  have : FiniteDimensional ℂ (Submodule.span ℂ S₀) := Submodule.finiteDimensional_of_le hS₀ψ
  have hT₀ : ∀ lam', r.IsRegularParameter hA hT R₁ lam' →
      intertwiningOperator hK hK' π σ iU l iV jV c π' w φA lam' ∈ Submodule.span ℂ S₀ :=
    fun lam' hlam' => mem_of_continuousOn_of_dense (regular := r.IsRegularParameter hA hT R₁)
      (fun _ e => r.isOpen_regularParameter_inCoordinates hA hT R₁ e)
      (fun n e x => (hRc n e x).mono fun s hs => hmono (le_max_right _ _) hs)
      (h₂mer 1).isOpenDenseInCoordinates (Submodule.span ℂ S₀)
      (fun lam'' h h' => Submodule.subset_span (show _ ∈ S₀ from ⟨lam'', h, h', rfl⟩)) hlam'
  obtain ⟨k, u, coeff, -, huS₀, hcoeff, hexpR, hexpD⟩ :=
    exists_independent_expansion_of_continuation (regular := r.IsRegularParameter hA hT) hmono
      (fun R _ e => r.isOpen_regularParameter_inCoordinates hA hT R e)
      (fun R _ e => r.nonempty_regularParameter_inCoordinates hA hT R e)
      (hM.1 1).isOpenDenseInCoordinates hMA S₀ hT₀
  have hu : ∀ j, u j ∈ coverSmoothTorusSections hsmooth hcalc rho π
      (parabolicCoverSubgroup σ iV l' jV) hK' H' χ' ∧
      IsInfiniteSubgroupFinite π (K.comap (ofInfinite F G).toMonoidHom) (u j) := by
    intro j
    obtain ⟨lam', hlam', hlam'D, hu⟩ := huS₀ j
    rw [← hu]
    refine ⟨?_, isInfiniteSubgroupFinite_of_mem_span π _ (S := Set.range ψ) ?_
      (hψspan lam' (hmono ((le_max_left _ _).trans (le_max_left _ _)) hlam'))⟩
    · rw [← hR₂ lam' (hmono ((le_max_right _ _).trans (le_max_left _ _)) hlam')]
      exact h₂S lam' hlam'D
    · rintro _ ⟨i, rfl⟩
      exact (hψaut i).2.2.1
  have huaut : ∀ j, IsCoverAutomorphicFunctionOn hsmooth hcalc π
      (parabolicCoverSubgroup σ iV l' jV) (K.comap (ofInfinite F G).toMonoidHom) rho (u j) :=
    fun j => ⟨(hu j).1.1.1, (hu j).1.1.2.1, (hu j).2, (hu j).1.1.2.2.1, (hu j).1.1.2.2.2⟩
  -- the `K_∞`-finite functional equation for the average
  have hKFE := hKfFE F G P M U Q M' V A A' p iU l a r hA hT q iV l' a' r' hA' hT' π' w c hG hU hV
    hl' hw E π σ jU jV hπ hσ hjU hjV K hK hK' rho hsmooth hcalc φA hmax hrho hφAaut
    (fun lam => coverRightCompactKernelAverage B ν wt (cP φ lam)) DP hPA.1 hPA.2 k u coeff DM
    huaut hcoeff hexpR (fun j => cQ (u j)) DQ (fun j g => (hcQ (u j) (hu j).1).1 g)
    (fun j => (hcQ (u j) (hu j).1).2) lam ⟨hlamP, hlamM⟩ hwlam x
  refine hKFE.trans ?_
  -- the averaged target Eisenstein continuation
  have hM'c : Continuous (cM φ lam) := hM'S.1.2.1.1
  obtain ⟨ReQ, hReQ, -⟩ := exists_regular_compactAverage_eisensteinSeries r' hA' hT' hG hV hπ hσ
    hjV hK' rho hM'c hM'S.1.1 hM'S.1.2.2.2
  have hQA : IsCoverMeromorphicContinuationOn (r'.IsRegularParameter hA' hT')
      (eisensteinSeries hK' π σ (coverRightCompactKernelAverage B ν wt (cM φ lam)))
      (fun mu => coverRightCompactKernelAverage B ν wt (cQ (cM φ lam) mu)) DQ :=
    IsCoverMeromorphicContinuationOn.compactAverage_of_frechetGerms σ hsmooth hcalc rho hN hrho
      (regular := r'.IsRegularParameter hA' hT') hmono' hπ hQ gQ B ν wt ⟨ReQ, fun mu hmu => hReQ mu hmu B ν hBK wt⟩
  have hAM' : coverRightCompactKernelAverage B ν wt (cM φ lam) =
      fun g => ∑ j, coeff j lam * u j g := by
    have h := hexpD lam hlamM
    rw [h]
    funext g
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  obtain ⟨Rlin, hRlin⟩ := exists_regular_eisensteinSeries_sum r' hA' hT' hG hV hπ hσ hjV hK' rho
    (fun j => (hu j).1.1.1) (fun j => (hu j).1.1.2.2.2)
  choose RQ hRQ using fun j => (hcQ (u j) (hu j).1).2
  have hcont₂ : IsCoverMeromorphicContinuationOn (r'.IsRegularParameter hA' hT')
      (eisensteinSeries hK' π σ (coverRightCompactKernelAverage B ν wt (cM φ lam)))
      (fun mu g => ∑ j, cQ (u j) mu g * coeff j lam) DQ := by
    refine ⟨fun g => isMeromorphicInCoordinatesOn_sum' _ hDQ fun j _ =>
      ((hcQ (u j) (hu j).1).1 g).mul_const' hDQ _, max Rlin (∑ j, |RQ j|), fun mu hmu => ?_⟩
    rw [hAM']
    funext g
    rw [hRlin mu (hmono' (le_max_left _ _) hmu)]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hRQ j mu (hmono' ((le_abs_self _).trans ((Finset.single_le_sum
      (fun i _ => abs_nonneg (RQ i)) (Finset.mem_univ j)).trans (le_max_right _ _))) hmu),
      mul_comm]
  have hkey := IsCoverMeromorphicContinuationOn.eq_of_mem
    (regular := r'.IsRegularParameter hA' hT') (fun hRR' h => hmono' hRR' h)
    (fun R _ e => r'.isOpen_regularParameter_inCoordinates hA' hT' R e)
    (fun R _ e => r'.nonempty_regularParameter_inCoordinates hA' hT' R e) hQA hcont₂ hwlam hwlam
  have hx := congrFun hkey x
  rw [hx]
  exact Finset.sum_congr rfl fun j _ => mul_comm _ _

end FunctionalEquation

end Langlands.Covering.CentralCover
