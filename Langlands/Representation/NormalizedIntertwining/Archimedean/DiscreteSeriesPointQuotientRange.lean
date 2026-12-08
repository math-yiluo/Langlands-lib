import Langlands.Representation.NormalizedIntertwining.Archimedean.AdjointAnalytic
import Langlands.Representation.NormalizedIntertwining.Archimedean.EntireDensity

/-! # Range containment from a neighborhood in the compact picture -/

noncomputable section

namespace Langlands.NormalizedIntertwining.Archimedean

open Filter _root_.Topology
open Langlands.GeneralLinear Langlands.Archimedean

attribute [local instance 100] LieRing.ofAssociativeRing

/-- Local containment in the range of an induced map given by a fixed compact
chart extends to the whole parameter space. -/
theorem MeromorphicFamily.range_le_of_eventually_range_le
    {F : Type} [RCLike F] {N : ℕ} {ι : Type} [Fintype ι]
    {B BJ BW : BlockShape N} {π : Blocks F B} {πJ : Blocks F BJ} {πW : Blocks F BW}
    {θ : (ι → ℂ) → Fin B.length → ℂ} {θJ : (ι → ℂ) → Fin BJ.length → ℂ}
    {θW : (ι → ℂ) → Fin BW.length → ℂ}
    (P : MeromorphicFamily π πW θ θW) (hadmW : ∀ i, IsAdmissibleGKModule (πW i).gkRep)
    (E : ∀ t, InducedMap πJ (θJ t) πW (θW t))
    (e : CompactChart F BJ →ₗ[ℂ] CompactChart F BW)
    (he : ∀ t f, compactRestriction ((E t).1 f) = e (compactRestriction f))
    {s : ι → ℂ} (hrange : ∀ᶠ t in 𝓝 s, LinearMap.range (P.num t).1 ≤ LinearMap.range (E t).1) :
    ∀ t, LinearMap.range (P.num t).1 ≤ LinearMap.range (E t).1 := by
  let c : inducedKFinite πJ 0 →ₗ[ℂ] CompactChart F BW := e.comp compactRestriction
  let V := LinearMap.range c
  have hmem (t : ι → ℂ) (v : inducedKFinite πW (θW t)) :
      compactRestriction v ∈ V ↔ v ∈ LinearMap.range (E t).1 := by
    constructor
    · rintro ⟨f, hf⟩
      refine ⟨changeExponents BJ πJ 0 (θJ t) f, compactRestriction_injective (θW t) ?_⟩
      rw [he, compactRestriction_changeExponents]
      exact hf
    · rintro ⟨f, rfl⟩
      refine ⟨changeExponents BJ πJ (θJ t) 0 f, ?_⟩
      change e (compactRestriction (changeExponents BJ πJ (θJ t) 0 f)) =
        compactRestriction ((E t).1 f)
      rw [he, compactRestriction_changeExponents]
  have hzero (f : inducedKFinite π 0) (t : ι → ℂ) :
      V.mkQ (P.chartNumerator t (compactRestriction f)) = 0 := by
    refine (Module.forall_dual_apply_eq_zero_iff ℂ _).mp fun ℓ => ?_
    let g (u : ι → ℂ) : ℂ := ℓ (V.mkQ (P.chartNumerator u (compactRestriction f)))
    change g t = 0
    have hg : Differentiable ℂ g := by
      obtain ⟨κ, _, k, m, D, _, hD⟩ := P.exists_chartNumerator_expansion hadmW f
      have hformula : g = fun u => ∑ j,
          P.chartNumerator u (compactRestriction f) (k j) (m j) * ℓ (V.mkQ (D j)) := by
        funext u
        dsimp only [g]
        rw [congrArg (fun v => ℓ (V.mkQ v)) (hD u)]
        simp only [map_sum, map_smul, smul_eq_mul]
      rw [hformula]
      exact Differentiable.fun_sum fun j _ =>
        (P.chartNumerator_differentiable (compactRestriction f) (k j) (m j)).mul_const _
    have hloc : ∀ᶠ u in 𝓝 s, g u = 0 := by
      filter_upwards [hrange] with u hu
      let f' := changeExponents B π 0 (θ u) f
      have hv : compactRestriction ((P.num u).1 f') ∈ V :=
        (hmem u _).2 (hu (LinearMap.mem_range_self (P.num u).1 f'))
      rw [P.chart, compactRestriction_changeExponents] at hv
      change ℓ (V.mkQ (P.chartNumerator u (compactRestriction f))) = 0
      rw [Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero V).mpr hv, map_zero]
    by_contra ht
    obtain ⟨U, hU, hopen, hs⟩ := mem_nhds_iff.mp hloc
    obtain ⟨u, hgu, hu⟩ := (dense_ne_zero_of_differentiable hg ⟨t, ht⟩).exists_mem_open
      hopen ⟨s, hs⟩
    exact hgu (hU hu)
  intro t v hv
  obtain ⟨f, rfl⟩ := hv
  apply (hmem t _).1
  rw [P.chart]
  exact (Submodule.Quotient.mk_eq_zero V).mp (by
    simpa only [compactRestriction_changeExponents, Submodule.mkQ_apply] using
      hzero (changeExponents B π (θ t) 0 f) t)

end Langlands.NormalizedIntertwining.Archimedean
