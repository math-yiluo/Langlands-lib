import Langlands.Representation.NormalizedIntertwining.Archimedean.AdjointTransport
import Langlands.Representation.NormalizedIntertwining.Archimedean.AdjacentPresentation
import Langlands.Representation.NormalizedIntertwining.Archimedean.CompactFamilyRange
import Langlands.Representation.Archimedean.RealLeviProducts
import Langlands.Group.ClosedPolarCompact

/-!
# Analytic lemmas for the adjoint property of the archimedean normalized operators

Compactness of `K = O(N)` or `U(N)`, continuity and integrability of the `K`-pairings of
`K`-finite induced vectors, finite expansions of numerator charts, and the identity theorem
along a complex line.
-/

noncomputable section

open scoped TensorProduct Manifold ContDiff Matrix.Norms.Operator
open MeasureTheory

namespace Langlands.NormalizedIntertwining.Archimedean

open Langlands.GeneralLinear Langlands.Archimedean

set_option backward.isDefEq.respectTransparency false

attribute [local instance 100] LieRing.ofAssociativeRing

variable {F : Type} [RCLike F] {N : ℕ}

/-! ### Compactness of `K` -/

theorem compactSpace_unitaryCompact_rclike (n : ℕ) : CompactSpace (unitaryCompact F n) :=
  isCompact_iff_compactSpace.mp (isCompact_unitaryCompact_set F n)

/-! ### Slices of `K`-finite vectors -/

theorem slice_sum_smul {B : BlockShape N} (s : Fin B.length → ℂ) {ι : Type} [Fintype ι]
    (c : ι → ℂ) (e : ι → Langlands.GeneralLinear N F → ℂ) (g : Langlands.GeneralLinear N F) :
    slice B s (∑ i, c i • e i) g = ∑ i, c i • slice B s (e i) g := by
  funext m
  simp only [slice, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

/-- The slices at the points of `K` of a `K`-finite vector `u` are finite combinations of fixed
functions on the Levi, with coefficients `k ↦ u(x_g k)`. -/
theorem exists_slice_expansion {B : BlockShape N} {π : Blocks F B} {s : Fin B.length → ℂ}
    (u : inducedKFinite π s) :
    ∃ (ι : Type) (_ : Fintype ι) (x : ι → Langlands.GeneralLinear N F) (e : ι → B.Levi F → ℂ),
      ∀ k : unitaryCompact F N,
        slice B s (u : Langlands.GeneralLinear N F → ℂ) k =
          ∑ g, (u : Langlands.GeneralLinear N F → ℂ) (x g * k) • e g := by
  classical
  let W : Submodule ℂ (Langlands.GeneralLinear N F → ℂ) :=
    Submodule.span ℂ (Set.range fun k : unitaryCompact F N =>
      Whittaker.rightTranslation ℂ (Langlands.GeneralLinear N F) (k : Langlands.GeneralLinear N F)
        (u : Langlands.GeneralLinear N F → ℂ))
  have : FiniteDimensional ℂ W := (mem_kFiniteVectors_iff _ _ _).mp u.2.2
  obtain ⟨ι, hι, x, f, -, hexp⟩ := RealLeviProducts.exists_interp W
  refine ⟨ι, hι, x, fun g => slice B s (f g) 1, fun k => ?_⟩
  have hmem : Whittaker.rightTranslation ℂ (Langlands.GeneralLinear N F)
      (k : Langlands.GeneralLinear N F) (u : Langlands.GeneralLinear N F → ℂ) ∈ W :=
    Submodule.subset_span ⟨k, rfl⟩
  have h := hexp _ hmem
  have h1 : slice B s (u : Langlands.GeneralLinear N F → ℂ) k =
      slice B s (Whittaker.rightTranslation ℂ (Langlands.GeneralLinear N F)
        (k : Langlands.GeneralLinear N F) (u : Langlands.GeneralLinear N F → ℂ)) 1 := by
    funext m
    simp only [slice, mul_one]
    rfl
  rw [h1, h, slice_sum_smul]
  rfl

/-- The `K`-pairing integrand of two `K`-finite induced vectors, for any sesquilinear form on
functions on the block Levis, is continuous on `K`. -/
theorem continuous_slice_pairing {B₁ B₂ : BlockShape N} {π₁ : Blocks F B₁} {π₂ : Blocks F B₂}
    {s₁ : Fin B₁.length → ℂ} {s₂ : Fin B₂.length → ℂ}
    (H : (B₁.Levi F → ℂ) →ₗ⋆[ℂ] (B₂.Levi F → ℂ) →ₗ[ℂ] ℂ)
    (u : inducedKFinite π₁ s₁) (v : inducedKFinite π₂ s₂) :
    Continuous fun k : unitaryCompact F N =>
      H (slice B₁ s₁ (u : Langlands.GeneralLinear N F → ℂ) k)
        (slice B₂ s₂ (v : Langlands.GeneralLinear N F → ℂ) k) := by
  obtain ⟨ι₁, _, x₁, e₁, h₁⟩ := exists_slice_expansion u
  obtain ⟨ι₂, _, x₂, e₂, h₂⟩ := exists_slice_expansion v
  have hu : Continuous (u : Langlands.GeneralLinear N F → ℂ) := u.2.1.1.continuous
  have hv : Continuous (v : Langlands.GeneralLinear N F → ℂ) := v.2.1.1.continuous
  have hk : Continuous fun k : unitaryCompact F N => (k : Langlands.GeneralLinear N F) :=
    continuous_subtype_val
  have key : (fun k : unitaryCompact F N =>
      H (slice B₁ s₁ (u : Langlands.GeneralLinear N F → ℂ) k)
        (slice B₂ s₂ (v : Langlands.GeneralLinear N F → ℂ) k)) = fun k : unitaryCompact F N =>
      ∑ g, ∑ g', starRingEnd ℂ ((u : Langlands.GeneralLinear N F → ℂ)
          (x₁ g * (k : Langlands.GeneralLinear N F))) *
        ((v : Langlands.GeneralLinear N F → ℂ) (x₂ g' * (k : Langlands.GeneralLinear N F)) *
          H (e₁ g) (e₂ g')) := by
    funext k
    rw [h₁, h₂, map_sum H, LinearMap.sum_apply]
    refine Finset.sum_congr rfl fun g _ => ?_
    rw [map_smulₛₗ, LinearMap.smul_apply, map_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun g' _ => ?_
    rw [map_smul, smul_eq_mul, smul_eq_mul]
  rw [key]
  refine continuous_finsetSum _ fun g _ => continuous_finsetSum _ fun g' _ => ?_
  exact (Complex.continuous_conj.comp (hu.comp (continuous_const.mul hk))).mul
    ((hv.comp (continuous_const.mul hk)).mul continuous_const)

theorem integrable_slice_pairing [MeasurableSpace (unitaryCompact F N)]
    [OpensMeasurableSpace (unitaryCompact F N)] (μ : Measure (unitaryCompact F N))
    [IsFiniteMeasureOnCompacts μ] {B₁ B₂ : BlockShape N} {π₁ : Blocks F B₁}
    {π₂ : Blocks F B₂} {s₁ : Fin B₁.length → ℂ} {s₂ : Fin B₂.length → ℂ}
    (H : (B₁.Levi F → ℂ) →ₗ⋆[ℂ] (B₂.Levi F → ℂ) →ₗ[ℂ] ℂ)
    (u : inducedKFinite π₁ s₁) (v : inducedKFinite π₂ s₂) :
    Integrable (fun k : unitaryCompact F N =>
      H (slice B₁ s₁ (u : Langlands.GeneralLinear N F → ℂ) k)
        (slice B₂ s₂ (v : Langlands.GeneralLinear N F → ℂ) k)) μ := by
  have := compactSpace_unitaryCompact_rclike (F := F) N
  have h := (continuous_slice_pairing H u v).continuousOn.integrableOn_compact'
    (μ := μ) isCompact_univ MeasurableSet.univ
  exact integrableOn_univ.mp h

/-! ### Functions linear on a subspace -/

theorem linearOn_sum {V : Type*} [AddCommGroup V] [Module ℂ V] (S : Submodule ℂ V)
    (Λ : V → ℂ) (hadd : ∀ x ∈ S, ∀ y ∈ S, Λ (x + y) = Λ x + Λ y)
    (hsmul : ∀ (a : ℂ), ∀ x ∈ S, Λ (a • x) = a * Λ x) {κ : Type*} (T : Finset κ)
    (c : κ → ℂ) (E : κ → V) (hE : ∀ g, E g ∈ S) :
    Λ (∑ g ∈ T, c g • E g) = ∑ g ∈ T, c g * Λ (E g) := by
  classical
  induction T using Finset.induction_on with
  | empty =>
    have h := hsmul 0 0 S.zero_mem
    simpa using h
  | insert a T ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, hadd _ (S.smul_mem _ (hE a)) _
      (S.sum_mem fun g _ => S.smul_mem _ (hE g)), hsmul _ _ (hE a), ih]

/-! ### Finite expansions of numerator charts -/

/-- The numerator charts of a family at a fixed compact restriction are finite combinations of
fixed charts in their span, with coefficients their values at finitely many points. -/
theorem MeromorphicFamily.exists_chartNumerator_expansion
    {ι : Type} [Fintype ι] {B B' : BlockShape N} {π : Blocks F B} {π' : Blocks F B'}
    {θ : (ι → ℂ) → Fin B.length → ℂ} {θ' : (ι → ℂ) → Fin B'.length → ℂ}
    (P : MeromorphicFamily π π' θ θ') (hadm : ∀ i, IsAdmissibleGKModule (π' i).gkRep)
    {s : Fin B.length → ℂ} (f : inducedKFinite π s) :
    ∃ (κ : Type) (_ : Fintype κ) (k : κ → unitaryCompact F N) (m : κ → B'.Levi F)
      (E : κ → CompactChart F B'),
      (∀ g, E g ∈ Submodule.span ℂ
        (Set.range fun t => P.chartNumerator t (compactRestriction f))) ∧
      ∀ t, P.chartNumerator t (compactRestriction f) =
        ∑ g, P.chartNumerator t (compactRestriction f) (k g) (m g) • E g := by
  classical
  obtain ⟨L, hL, hmem⟩ := P.exists_finiteDimensional_chartNumerator_range B hadm s f
  let Sp : Submodule ℂ (CompactChart F B') :=
    Submodule.span ℂ (Set.range fun t => P.chartNumerator t (compactRestriction f))
  have hle : Sp ≤ L := Submodule.span_le.mpr (Set.range_subset_iff.mpr hmem)
  have : FiniteDimensional ℂ Sp := Submodule.finiteDimensional_of_le hle
  let e := LinearEquiv.curry ℂ ℂ (unitaryCompact F N) (B'.Levi F)
  let W : Submodule ℂ (unitaryCompact F N × B'.Levi F → ℂ) := Sp.map e.symm.toLinearMap
  have : FiniteDimensional ℂ W := inferInstance
  obtain ⟨κ, hκ, x, b, hb, hexp⟩ := RealLeviProducts.exists_interp W
  refine ⟨κ, hκ, fun g => (x g).1, fun g => (x g).2, fun g => e (b g), fun g => ?_, fun t => ?_⟩
  · obtain ⟨y, hy, hye⟩ := Submodule.mem_map.mp (hb g)
    have : e (b g) = y := by
      rw [← hye]
      exact e.apply_symm_apply y
    show e (b g) ∈ _
    rw [this]
    exact hy
  · have hW : e.symm (P.chartNumerator t (compactRestriction f)) ∈ W :=
      Submodule.mem_map_of_mem (Submodule.subset_span ⟨t, rfl⟩)
    have h := congrArg e (hexp _ hW)
    rw [e.apply_symm_apply, map_sum] at h
    conv_lhs => rw [h]
    refine Finset.sum_congr rfl fun g _ => ?_
    rw [map_smul]
    rfl

/-- A function linear on the span of the numerator charts at a fixed compact restriction is
holomorphic along every holomorphic curve of parameters. -/
theorem MeromorphicFamily.differentiable_linearOn_chartNumerator
    {ι : Type} [Fintype ι] {B B' : BlockShape N} {π : Blocks F B} {π' : Blocks F B'}
    {θ : (ι → ℂ) → Fin B.length → ℂ} {θ' : (ι → ℂ) → Fin B'.length → ℂ}
    (P : MeromorphicFamily π π' θ θ') (hadm : ∀ i, IsAdmissibleGKModule (π' i).gkRep)
    {s : Fin B.length → ℂ} (f : inducedKFinite π s) (Λ : CompactChart F B' → ℂ)
    (hadd : ∀ x ∈ Submodule.span ℂ (Set.range fun t => P.chartNumerator t (compactRestriction f)),
      ∀ y ∈ Submodule.span ℂ (Set.range fun t => P.chartNumerator t (compactRestriction f)),
        Λ (x + y) = Λ x + Λ y)
    (hsmul : ∀ (a : ℂ),
      ∀ x ∈ Submodule.span ℂ (Set.range fun t => P.chartNumerator t (compactRestriction f)),
        Λ (a • x) = a * Λ x)
    {u : ℂ → ι → ℂ} (hu : Differentiable ℂ u) :
    Differentiable ℂ fun z => Λ (P.chartNumerator (u z) (compactRestriction f)) := by
  obtain ⟨κ, _, k, m, E, hE, hexp⟩ := P.exists_chartNumerator_expansion hadm f
  have h : (fun z => Λ (P.chartNumerator (u z) (compactRestriction f))) = fun z =>
      ∑ g, P.chartNumerator (u z) (compactRestriction f) (k g) (m g) * Λ (E g) := by
    funext z
    have := linearOn_sum _ Λ hadd hsmul Finset.univ
      (fun g => P.chartNumerator (u z) (compactRestriction f) (k g) (m g)) E hE
    rw [← hexp (u z)] at this
    exact this
  rw [h]
  exact Differentiable.fun_sum fun g _ =>
    ((P.chartNumerator_differentiable _ (k g) (m g)).comp hu).mul_const _

/-! ### Holomorphy under conjugation of the variable -/

theorem differentiable_conj_conj {f : ℂ → ℂ} (hf : Differentiable ℂ f) :
    Differentiable ℂ fun z => starRingEnd ℂ (f (starRingEnd ℂ z)) := by
  intro z
  have h := (hf (starRingEnd ℂ z)).conj_conj
  rw [Complex.conj_conj] at h
  exact h

/-! ### The identity theorem along a line -/

theorem eq_zero_of_mul_eq_zero_on {f g : ℂ → ℂ} (hf : Differentiable ℂ f)
    (hg : Differentiable ℂ g) (hf0 : ∃ z, f z ≠ 0) {U : Set ℂ} (hU : IsOpen U)
    (hUne : U.Nonempty) (h : ∀ z ∈ U, f z * g z = 0) (z : ℂ) : g z = 0 := by
  obtain ⟨z₀, hz₀⟩ := hUne
  have hfg : ∀ w, f w * g w = 0 := by
    have hev : (fun w => f w * g w) =ᶠ[nhds z₀] 0 :=
      Filter.mem_of_superset (hU.mem_nhds hz₀) fun w hw => h w hw
    have han : AnalyticOnNhd ℂ (fun w => f w * g w) Set.univ :=
      fun w _ => (hf.mul hg).analyticAt w
    intro w
    exact han.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ
      (Set.mem_univ z₀) hev (Set.mem_univ w)
  by_contra hgz
  have hne : ∀ᶠ w in nhds z, g w ≠ 0 := hg.continuous.continuousAt.eventually_ne hgz
  have hev : f =ᶠ[nhds z] 0 := hne.mono fun w hw => by
    have := hfg w
    simpa [hw] using this
  have han : AnalyticOnNhd ℂ f Set.univ := fun w _ => hf.analyticAt w
  have hfz : ∀ w, f w = 0 := fun w =>
    han.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ (Set.mem_univ z) hev
      (Set.mem_univ w)
  obtain ⟨w, hw⟩ := hf0
  exact hw (hfz w)

theorem eq_zero_of_prod_mul_eq_zero_on {κ : Type*} (T : Finset κ) (f : κ → ℂ → ℂ)
    (hf : ∀ i ∈ T, Differentiable ℂ (f i)) (hf0 : ∀ i ∈ T, ∃ z, f i z ≠ 0) {g : ℂ → ℂ}
    (hg : Differentiable ℂ g) {U : Set ℂ} (hU : IsOpen U) (hUne : U.Nonempty)
    (h : ∀ z ∈ U, (∏ i ∈ T, f i z) * g z = 0) (z : ℂ) : g z = 0 := by
  classical
  have key : ∀ T' : Finset κ, T' ⊆ T → ∀ g : ℂ → ℂ, Differentiable ℂ g →
      (∀ z ∈ U, (∏ i ∈ T', f i z) * g z = 0) → ∀ z, g z = 0 := by
    intro T'
    induction T' using Finset.induction_on with
    | empty =>
      intro _ g hg h z
      refine eq_zero_of_mul_eq_zero_on (f := fun _ => 1) (differentiable_const _) hg
        ⟨0, one_ne_zero⟩ hU hUne (fun w hw => ?_) z
      simpa using h w hw
    | insert a T' ha ih =>
      intro hsub g hg h z
      have haT : a ∈ T := hsub (Finset.mem_insert_self a T')
      have hsub' : T' ⊆ T := fun i hi => hsub (Finset.mem_insert_of_mem hi)
      have hg' : Differentiable ℂ fun w => (∏ i ∈ T', f i w) * g w :=
        (Differentiable.fun_finsetProd fun i hi => hf i (hsub' hi)).mul hg
      have h0 : ∀ w, (∏ i ∈ T', f i w) * g w = 0 :=
        eq_zero_of_mul_eq_zero_on (hf a haT) hg' (hf0 a haT) hU hUne fun w hw => by
          have := h w hw
          rw [Finset.prod_insert ha, mul_assoc] at this
          exact this
      exact ih hsub' g hg (fun w _ => h0 w) z
  exact key T subset_rfl g hg h z

end Langlands.NormalizedIntertwining.Archimedean
