import Langlands.Covering.KazhdanPatterson.KPComplexIntertwiningDecomposition
import Langlands.Covering.KazhdanPatterson.KPComplexJacquetFunctionalEquationReductionStatement

/-!
# Theorem I.6.6 of Kazhdan–Patterson over `ℂ` from three subsidiary statements

This module derives `KPComplexJacquetFunctionalEquationStatement` from
`KPComplexIntertwiningConvergenceStatement` (convergence and holomorphy of the intertwining
integrals), `KPComplexJacquetEntireContinuationStatement` (entire continuation of the Jacquet
integral in one flat family) and `KPComplexSimpleJacquetFunctionalEquationStatement` (the
functional equation for a simple reflection and entire continuations, on some nonempty open set)
(`kpComplexJacquetFunctionalEquation_of`), and so proves
`KPComplexJacquetFunctionalEquationReductionStatement`
(`kpComplexJacquetFunctionalEquationReduction`).

The steps.

* For a simple reflection `τ`, the functional equation holds at every point of
  `kpComplexIntertwiningRegion τ` and for every `U(r)`-finite function of the principal series
  (`kpComplexSimpleJacquetFunctionalEquation_apply`): through the flat family of the function,
  the decomposition `I_τ (F s) = ∑ i, c i s • G i (s ∘ τ⁻¹)` of
  `exists_kpComplexIntertwiningIntegral_decomposition` makes both sides holomorphic on the convex
  open region, and they agree on the nonempty open set given by the simple statement.
* By induction on the number of inversions, writing `σ = τ σ'` with lengths adding, using
  `I_{τ σ'} = I_τ ∘ I_{σ'}` and the multiplicativity of the factor, the functional equation holds
  pointwise on `kpComplexIntertwiningRegion σ` for every `σ` and all entire continuations
  (`kpComplexJacquetFunctionalEquation_entire`).
* An arbitrary meromorphic continuation agrees with an entire one, in each flat family, on an open
  dense set (`IsKPComplexJacquetContinuation.exists_eq_entire`); through the decomposition of
  `I_σ (F s)` the functional equation follows on the intersection of the region with finitely many
  open dense sets.
-/

noncomputable section

open MeasureTheory Filter Topology Set

set_option autoImplicit false

namespace Langlands.KazhdanPatterson

open Langlands.Archimedean
open Langlands.GeneralLinear (permutationInversionCount)
open Langlands.Analysis.Meromorphic

variable {r : ℕ}

/-- The factor of `σ = 1` is `1`. -/
theorem kpComplexJacquetFactor_one (k : Fin r → ℤ) (s : Fin r → ℂ) :
    kpComplexJacquetFactor (1 : Equiv.Perm (Fin r)) k s = 1 := by
  rw [kpComplexJacquetFactor_eq]
  have he : kpComplexInversionPairs (1 : Equiv.Perm (Fin r)) = ∅ := by
    refine Finset.eq_empty_of_forall_notMem fun p hp => ?_
    rw [kpComplexInversionPairs, Finset.mem_filter] at hp
    exact lt_asymm hp.2.1 hp.2.2
  rw [he, Finset.prod_empty]

-- The charts on units need reduction through the normed-ring instances of matrices.
open scoped Matrix.Norms.Operator in
set_option backward.isDefEq.respectTransparency false in
theorem continuous_of_mem_principalSeries_complex {χ : ℕ → ℂˣ → ℂ}
    {f : Langlands.GeneralLinear r ℂ → ℂ} (hf : f ∈ principalSeries ℂ r χ) : Continuous f :=
  hf.1.continuous

theorem continuous_comp_symm (σ : Equiv.Perm (Fin r)) :
    Continuous (fun s : Fin r → ℂ => s ∘ σ.symm) :=
  continuous_pi fun i => continuous_apply (σ.symm i)

theorem differentiable_comp_symm (σ : Equiv.Perm (Fin r)) :
    Differentiable ℂ (fun s : Fin r → ℂ => s ∘ σ.symm) :=
  differentiable_pi.mpr fun i => differentiable_apply (σ.symm i)

/-- The map `s ↦ s ∘ σ⁻¹` is open: it is a homeomorphism with inverse `t ↦ t ∘ σ`. -/
theorem isOpenMap_comp_symm (σ : Equiv.Perm (Fin r)) :
    IsOpenMap (fun s : Fin r → ℂ => s ∘ σ.symm) := by
  let e : (Fin r → ℂ) ≃ₜ (Fin r → ℂ) :=
    { toFun := fun s => s ∘ σ.symm
      invFun := fun t => t ∘ σ
      left_inv := fun s => by
        funext x
        simp
      right_inv := fun t => by
        funext x
        simp
      continuous_toFun := continuous_comp_symm σ
      continuous_invFun := continuous_pi fun i => continuous_apply (σ i) }
  exact e.isOpenMap

/-- **The functional equation for a simple reflection, pointwise.** For `τ = (i i+1)`, entire
continuations `Λ` for `k` and `Λ'` for `k ∘ τ⁻¹`, every `s ∈ kpComplexIntertwiningRegion τ` and every
`U(r)`-finite `f` of the principal series of `(k, s)`:
`Λ'(s ∘ τ⁻¹)(I_τ f) = kpComplexJacquetFactor τ k s · Λ s f`. -/
theorem kpComplexSimpleJacquetFunctionalEquation_apply
    (hA : KPComplexIntertwiningConvergenceStatement)
    (hC : KPComplexSimpleJacquetFunctionalEquationStatement)
    {k : Fin r → ℤ} {i j : Fin r} (hij : (j : ℕ) = i + 1)
    {Λ Λ' : (Fin r → ℂ) → (Langlands.GeneralLinear r ℂ → ℂ) →ₗ[ℂ] ℂ}
    (hΛ : IsKPComplexEntireJacquetContinuation k Λ)
    (hΛ' : IsKPComplexEntireJacquetContinuation (k ∘ (Equiv.swap i j).symm) Λ')
    {s : Fin r → ℂ} (hs : s ∈ kpComplexIntertwiningRegion (Equiv.swap i j))
    {f : Langlands.GeneralLinear r ℂ → ℂ}
    (hf : f ∈ kFiniteFunctions (principalSeries ℂ r (kpComplexCharacterFamily k s))
      (unitaryCompact ℂ r)) :
    Λ' (s ∘ (Equiv.swap i j).symm) (kpComplexIntertwiningIntegral (Equiv.swap i j) f) =
      kpComplexJacquetFactor (Equiv.swap i j) k s * Λ s f := by
  set τ := Equiv.swap i j with hτ
  set F := kpComplexFlatExtension f with hFdef
  have hF : IsKPComplexFlatFamily k F := isKPComplexFlatFamily_flatExtension hf
  have hF0 : F 0 ∈ kFiniteFunctions (principalSeries ℂ r (kpComplexCharacterFamily k 0))
      (unitaryCompact ℂ r) := kpComplexFlatExtension_mem hf 0
  have hFs : F s = f := kpComplexFlatExtension_apply_self hf
  obtain ⟨W, hWo, ⟨w, hw⟩, hWsub, hW⟩ := hC r k i j hij Λ Λ' hΛ hΛ' F hF hF0
  obtain ⟨ι, _, c, G, hc, hG, hdec⟩ :=
    exists_kpComplexIntertwiningIntegral_decomposition hA τ hF hF0
  let g : (Fin r → ℂ) → ℂ := fun t => ∑ b, c b t * Λ' (t ∘ τ.symm) (G b (t ∘ τ.symm))
  have hgl : ∀ t ∈ kpComplexIntertwiningRegion τ,
      Λ' (t ∘ τ.symm) (kpComplexIntertwiningIntegral τ (F t)) = g t := by
    intro t ht
    rw [hdec t ht, map_sum]
    exact Finset.sum_congr rfl fun b _ => by rw [map_smul, smul_eq_mul]
  have hgd : DifferentiableOn ℂ g (kpComplexIntertwiningRegion τ) :=
    DifferentiableOn.fun_sum fun b _ => (hc b).mul
      (((hΛ' (G b) (hG b)).1.comp (differentiable_comp_symm τ)).differentiableOn)
  have hhd : DifferentiableOn ℂ (fun t => kpComplexJacquetFactor τ k t * Λ t (F t))
      (kpComplexIntertwiningRegion τ) :=
    (differentiableOn_kpComplexJacquetFactor τ k).mul (hΛ F hF).1.differentiableOn
  have heq := eqOn_of_isPreconnected_of_eventuallyEq hgd hhd
    (kpComplexIntertwiningRegion_isOpen τ) (convex_kpComplexIntertwiningRegion τ).isPreconnected
    (hWsub hw) (Filter.eventuallyEq_of_mem (hWo.mem_nhds hw) fun t ht =>
      (hgl t (hWsub ht)).symm.trans (hW t ht))
  have h : Λ' (s ∘ τ.symm) (kpComplexIntertwiningIntegral τ (F s)) =
      kpComplexJacquetFactor τ k s * Λ s (F s) := (hgl s hs).trans (heq hs)
  rw [hFs] at h
  exact h

/-- **The functional equation for entire continuations, pointwise.** For every permutation `σ`
(by induction on its number `n` of inversions), all entire continuations `Λ` for `k` and `Λ'` for
`k ∘ σ⁻¹`, every `s ∈ kpComplexIntertwiningRegion σ` and every `U(r)`-finite `f` of the principal
series of `(k, s)`: `Λ'(s ∘ σ⁻¹)(I_σ f) = kpComplexJacquetFactor σ k s · Λ s f`. -/
theorem kpComplexJacquetFunctionalEquation_entire
    (hA : KPComplexIntertwiningConvergenceStatement)
    (hB : KPComplexJacquetEntireContinuationStatement)
    (hC : KPComplexSimpleJacquetFunctionalEquationStatement) :
    ∀ (n : ℕ) (σ : Equiv.Perm (Fin r)), permutationInversionCount r σ = n →
      ∀ (k : Fin r → ℤ) (Λ Λ' : (Fin r → ℂ) → (Langlands.GeneralLinear r ℂ → ℂ) →ₗ[ℂ] ℂ),
        IsKPComplexEntireJacquetContinuation k Λ →
        IsKPComplexEntireJacquetContinuation (k ∘ σ.symm) Λ' →
        ∀ s ∈ kpComplexIntertwiningRegion σ, ∀ f ∈ kFiniteFunctions
          (principalSeries ℂ r (kpComplexCharacterFamily k s)) (unitaryCompact ℂ r),
          Λ' (s ∘ σ.symm) (kpComplexIntertwiningIntegral σ f) =
            kpComplexJacquetFactor σ k s * Λ s f := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro σ hσn k Λ Λ' hΛ hΛ' s hs f hf
  by_cases hσ : σ = 1
  · subst hσ
    rw [kpComplexIntertwiningIntegral_one, kpComplexJacquetFactor_one, one_mul]
    exact hΛ'.apply_eq hΛ hf
  · obtain ⟨i, j, hij, σ', rfl, hlt, hadd⟩ := exists_simpleReflection_mul hσ
    obtain ⟨hs', hs''⟩ := mem_kpComplexIntertwiningRegion_of_mul hadd hs
    have hps := (Submodule.mem_inf.mp hf).1
    have hcomp : kpComplexIntertwiningIntegral (Equiv.swap i j * σ') f =
        kpComplexIntertwiningIntegral (Equiv.swap i j) (kpComplexIntertwiningIntegral σ' f) :=
      funext fun g => kpComplexIntertwiningIntegral_mul hadd (continuous_of_mem_principalSeries_complex hps) g
        (((hA r k (Equiv.swap i j * σ')).1 s hs f hps).1 g)
    have hg := kpComplexIntertwiningIntegral_mem_kFinite hA hs' hf
    obtain ⟨Λ'', hΛ''⟩ := exists_isKPComplexEntireJacquetContinuation hA hB (k ∘ σ'.symm)
    have h₁ := ih _ (by omega) σ' rfl k Λ Λ'' hΛ hΛ'' s hs' f hf
    have hs₁ : s ∘ (Equiv.swap i j * σ').symm = (s ∘ σ'.symm) ∘ (Equiv.swap i j).symm := rfl
    have h₂ := kpComplexSimpleJacquetFunctionalEquation_apply hA hC hij hΛ'' hΛ' hs'' hg
    rw [hcomp, hs₁, h₂, h₁, kpComplexJacquetFactor_mul hadd, mul_assoc]

/-- **Theorem I.6.6 of Kazhdan–Patterson over `ℂ`**, from the convergence and holomorphy of the
intertwining integrals, the entire continuation of the Jacquet integral in each flat family, and
the functional equation for simple reflections. -/
theorem kpComplexJacquetFunctionalEquation_of
    (hA : KPComplexIntertwiningConvergenceStatement)
    (hB : KPComplexJacquetEntireContinuationStatement)
    (hC : KPComplexSimpleJacquetFunctionalEquationStatement) :
    KPComplexJacquetFunctionalEquationStatement := by
  intro r k
  refine ⟨fun F hF s hs => integrable_kpComplexCoordinateJacquetIntegrand_of_dominant hA hs (hF.1 s), ?_, ?_⟩
  · obtain ⟨Λ, hΛ⟩ := exists_isKPComplexEntireJacquetContinuation hA hB k
    exact ⟨Λ, hΛ.isKPComplexJacquetContinuation⟩
  intro σ
  refine ⟨fun F hF s hs => (hA r k σ).1 s hs (F s) (hF.1 s), ?_⟩
  intro Λ Λ' hΛ hΛ' F hF h0
  obtain ⟨Λe, hΛe⟩ := exists_isKPComplexEntireJacquetContinuation hA hB k
  obtain ⟨Λ'e, hΛ'e⟩ := exists_isKPComplexEntireJacquetContinuation hA hB (k ∘ σ.symm)
  obtain ⟨ι, _, c, G, -, hG, hdec⟩ :=
    exists_kpComplexIntertwiningIntegral_decomposition hA σ hF h0
  obtain ⟨U₀, hU₀o, hU₀d, hU₀⟩ := hΛ.exists_eq_entire hΛe hF
  choose V hVo hVd hV using fun b => hΛ'.exists_eq_entire hΛ'e (hG b)
  set O := U₀ ∩ ⋂ b, (fun s : Fin r → ℂ => s ∘ σ.symm) ⁻¹' V b with hOdef
  have hVo' : ∀ b, IsOpen ((fun s : Fin r → ℂ => s ∘ σ.symm) ⁻¹' V b) :=
    fun b => (hVo b).preimage (continuous_comp_symm σ)
  have hOo : IsOpen O := hU₀o.inter (isOpen_iInter_of_finite hVo')
  have hOd : Dense O := hU₀d.inter_of_isOpen_left
    (dense_iInter_of_isOpen hVo' fun b => (hVd b).preimage (isOpenMap_comp_symm σ)) hU₀o
  refine ⟨kpComplexIntertwiningRegion σ ∩ O, (kpComplexIntertwiningRegion_isOpen σ).inter hOo,
    hOd.inter_open_nonempty _ (kpComplexIntertwiningRegion_isOpen σ)
      (kpComplexIntertwiningRegion_nonempty σ), inter_subset_left, ?_⟩
  rintro s ⟨hs, hsU₀, hsV⟩
  rw [mem_iInter] at hsV
  have hfe := kpComplexJacquetFunctionalEquation_entire hA hB hC _ σ rfl k Λe Λ'e hΛe hΛ'e s hs
    (F s) (SimpleLineFamily.mem_kFinite hF h0 s)
  rw [hU₀ s hsU₀, ← hfe, hdec s hs, map_sum, map_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [map_smul, map_smul, hV b _ (hsV b)]

/-- Theorem I.6.6 of Kazhdan–Patterson over `ℂ` follows from the convergence and holomorphy of
the intertwining integrals, the entire continuation of the Jacquet integral in each flat family and
the functional equation for simple reflections and entire continuations. -/
theorem kpComplexJacquetFunctionalEquationReduction :
    KPComplexJacquetFunctionalEquationReductionStatement :=
  fun hA hB hC => kpComplexJacquetFunctionalEquation_of hA hB hC

end Langlands.KazhdanPatterson
