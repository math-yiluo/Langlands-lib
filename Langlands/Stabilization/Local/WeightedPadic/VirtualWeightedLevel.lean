import Langlands.Stabilization.Local.WeightedPadic.VirtualWeighted
import Langlands.Topology.LocallyProfiniteProof

/-! # Uniform level for the weighted trace of a twisted induced action -/

noncomputable section
open Classical CategoryTheory AlgebraicGeometry MeasureTheory Filter
open scoped CategoryTheory.MonObj Topology

namespace Langlands.Stabilization.Local.WeightedPadic
open GroupScheme Endoscopy Endoscopy.SimultaneousTransfer Spectral HarmonicAnalysis
open HarishChandraSchwartz HeightChart
open scoped Endoscopy.SimultaneousTransfer.PointInstances
attribute [local instance] Weighted.twistedPointTotallyDisconnected

universe u v r

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {X M : SourceSpace F} (L : SourceLevi X M)
  {E : Type v} [AddCommGroup E] [Module ℝ E] {Λ : AddSubgroup E}
  (e : Weighted.HeightImage M.α ≃+ Λ)

/-- The Iwasawa measure formula detects a locally constant section by its compact restriction. -/
theorem section_eq_zero_of_compact {τ : TemperedOmega.{u} M} {s : RealTorus Λ}
    (v : sections L e τ s) (hv : ∀ k ∈ L.L.chart.K, v.val k = 0) : v = 0 := by
  apply Subtype.ext
  funext x
  change v.val x = 0
  by_contra hx
  have ho := v.property.1.isOpen_fiber (v.val x)
  have hp := ho.measure_pos X.D.dg (Set.nonempty_of_mem (show x ∈ {g | v.val g = v.val x} from rfl))
  have hi := L.measures.iwasawa
  unfold ParabolicChart.Iwasawa at hi
  have hm : Measurable (fun q : rationalPoints M.G × (L.L.chart.U × L.L.chart.K) =>
      L.L.chart.i q.1 * L.L.chart.uk q.2) := by
    unfold ParabolicChart.uk
    exact (L.L.chart.i.continuous.measurable.comp measurable_fst).mul
      ((measurable_subtype_coe.comp measurable_snd.fst).mul
        (measurable_subtype_coe.comp measurable_snd.snd))
  rw [hi, Measure.map_apply hm ho.measurableSet] at hp
  · have he : (fun q : rationalPoints M.G × (L.L.chart.U × L.L.chart.K) =>
        L.L.chart.i q.1 * L.L.chart.uk q.2) ⁻¹' {g | v.val g = v.val x} = ∅ := by
      apply Set.eq_empty_of_forall_notMem
      rintro ⟨m, a, k⟩ h
      change v.val (L.L.chart.i m * (a.val * k.val)) = v.val x at h
      rw [← mul_assoc, v.property.2 m a k.val, hv _ k.property, map_zero, smul_zero] at h
      exact hx h.symm
    rw [he, measure_empty] at hp
    exact lt_irrefl _ hp

/-- Shrink the Levi level uniformly in the compact picture, also trivializing
both the ordinary modulus and all the unramified twists. -/
theorem exists_inducing_level (K : CompactOpenSubgroup (rationalPoints X.G)) :
    ∃ H : CompactOpenSubgroup (rationalPoints M.G), ∀ h : H.toSubgroup,
      (∀ s, inducingFactor L e s h.val = 1) ∧
      ∀ k ∈ L.L.chart.K, k⁻¹ * L.L.chart.i h.val * k ∈ K.toSubgroup := by
  have hk : ∀ᶠ m in 𝓝 (1 : rationalPoints M.G), ∀ k ∈ L.L.chart.K,
      k⁻¹ * L.L.chart.i m * k ∈ K.toSubgroup := by
    apply L.L.chart.compact.eventually_forall_of_forall_eventually
    intro k _
    have hc : Continuous (fun p : rationalPoints M.G × rationalPoints X.G =>
        p.2⁻¹ * L.L.chart.i p.1 * p.2) := by fun_prop
    exact (K.val.isOpen.preimage hc).mem_nhds (by simp)
  have ha : ∀ᶠ m in 𝓝 (1 : rationalPoints M.G), ∀ s, inducingFactor L e s m = 1 := by
    filter_upwards [L.L.chart.smooth.eventually_eq 1,
      (Weighted.twistedHeight M.α).loc.eventually_eq 1] with m hr ht
    intro s
    have h0 : (Weighted.twistedHeight M.α).height m = 0 := by
      unfold HeightChart.height
      rw [ht]
      change 0 + (Weighted.twistedHeight M.α).linear 0 = 0
      rw [map_zero, zero_add]
    have hpos : (L.L.chart.root 1 : ℂ) ≠ 0 := by
      exact_mod_cast (L.L.chart.positive 1).ne'
    simp [inducingFactor, h0, hr, hpos, phase]
  obtain ⟨H, hH, hsub⟩ :=
    ((Langlands.Topology.LocallyProfiniteProof.vanDantzig (rationalPoints M.G)).mp
      Langlands.Topology.isLocallyProfinite_of_mathlib).2 _ (ha.and hk)
  exact ⟨⟨H, hH⟩, fun h => hsub h.property⟩

/-- Normalized induction with no vectors at the inducing level has no vectors
at the prescribed ambient level. The compact identification only enters through
its being a linear equivalence to the space of sections at the given twist. -/
theorem induced_fixed_eq_zero (K : CompactOpenSubgroup (rationalPoints X.G))
    (H : CompactOpenSubgroup (rationalPoints M.G))
    (hH : ∀ h : H.toSubgroup, (∀ s, inducingFactor L e s h.val = 1) ∧
      ∀ k ∈ L.L.chart.K, k⁻¹ * L.L.chart.i h.val * k ∈ K.toSubgroup)
    (τ : TemperedOmega.{u} M)
    (hτ : ∀ v : τ.π, (∀ h : H.toSubgroup, τ.π.representation h.val v = v) → v = 0)
    {R₀ P} (hP : Induces L e τ R₀ P) (s : RealTorus Λ) (v : sections L e τ 0)
    (hv : v ∈ fixedVectors (P.ρ s) K.toSubgroup) : v = 0 := by
  change ∀ d : K.toSubgroup, P.ρ s d.val v = v at hv
  apply (R₀ s).injective
  rw [map_zero]
  apply section_eq_zero_of_compact L e
  intro k hk
  apply hτ
  intro h
  have htr := hP.1 s (k⁻¹ * L.L.chart.i h.val * k) v k
  rw [hv ⟨_, (hH h).2 k hk⟩, ← mul_assoc k, mul_inv_cancel_left] at htr
  have hcov := (R₀ s v).property.2 h.val 1 k
  rw [(hH h).1 s, one_smul, Subgroup.coe_one, mul_one] at hcov
  exact hcov.symm.trans htr.symm

/-- Any weighted family and any linear extension of it have the same level bound. -/
theorem weighted_level {L : SourceLevi X M}
    {B : Type r} [NormedAddCommGroup B] [InnerProductSpace ℝ B] [FiniteDimensional ℝ B]
    {R : Finset B} {a : Submodule ℝ B} (C : RationalChambers L e R a)
    (J : RationalFamily.{u} X M Λ) (hJ : C.IsWeightedFamily J)
    (w : traceSpan.{u} M e →ₗ[ℂ] Distribution (rationalPoints X.G))
    (hw : ∀ τ s, w (traceVector e τ s) = J τ s)
    (K : CompactOpenSubgroup (rationalPoints X.G)) :
    ∃ H : CompactOpenSubgroup (rationalPoints M.G),
      ∀ f : SchwartzBruhat (rationalPoints X.G), IsBiInvariant K.toSubgroup f →
        ∀ x ∈ withoutFixed e H, w x f = 0 := by
  obtain ⟨H, hH⟩ := exists_inducing_level C.baseChart e K
  refine ⟨H, ?_⟩
  intro f hf
  have htest : f ∈ Hecke.TestFunction.biInvariant K.toSubgroup K.toSubgroup := by
    constructor
    · intro k x
      simpa only [mul_one] using hf k.val k.property 1 K.val.one_mem x
    · intro k x
      simpa only [one_mul] using hf 1 K.val.one_mem k.val k.property x
  intro x hx
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨τ, s, rfl, hτ⟩ := hx
    obtain ⟨R₀, P, W, -, hP, -, hJP⟩ := hJ τ
    rw [hw, hJP, InducedAction.weightedCharacter, BaseChange.twistedDistribution_apply]
    refine (congrArg FiniteRankEnd.trace ?_).trans (map_zero _)
    apply Subtype.ext
    apply LinearMap.ext
    intro v
    exact induced_fixed_eq_zero C.baseChart e K H hH τ hτ hP s _
      (Hecke.integratedAction_mem_fixedVectors X.D.dg (P.ρ s) (P.admissible s).1 htest
        (P.origin s (W s v)))
  | zero => simp
  | add _ _ _ _ h₁ h₂ => simp [map_add, h₁, h₂]
  | smul c _ _ h => simp [map_smul, h]

end Langlands.Stabilization.Local.WeightedPadic
