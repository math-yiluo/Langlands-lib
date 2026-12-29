import Langlands.Stabilization.Local.WeightedPadic.HeightSupport
import Langlands.Stabilization.Local.HeightCutoffProof

/-! # Height support of p-adic weighted characters and Levi traces -/

noncomputable section
open Classical MeasureTheory

namespace Langlands.Stabilization.Local.WeightedPadic
open BaseChange HarmonicAnalysis Spectral

universe u v w t r q

/-- Averaging a scalar identity over the ambient torus rules out any nontrivial phase. -/
private theorem zero_of_phase_invariant {E : Type r} [AddCommGroup E] [Module ℝ E]
    {Γ : AddSubgroup E} (hΓ : FullLattice Γ) {z : Γ} (hz : z ≠ 0) (c : ℂ)
    (hc : ∀ ν : RealTorus Γ, phase z ν * c = c) : c = 0 := by
  obtain ⟨τ, ⟨hτ, hprob⟩, _⟩ := (spectralMeasure Γ hΓ).2.2.1
  calc
    c = ∫ _ : RealTorus Γ, c ∂τ := by simp
    _ = ∫ ν, phase z ν * c ∂τ := by simp_rw [hc]
    _ = 0 := by rw [integral_mul_const, integral_phase hΓ τ, ite_eq_right hz, zero_mul]

/-- A form supported at one height evaluates every height multiplier at that height. -/
private theorem multiplier_of_slice_vanishing {G : Type t} [Group G] [TopologicalSpace G]
    {E : Type r} [AddCommGroup E] {Γ : AddSubgroup E} (C : HeightChart G Γ)
    (L : SchwartzBruhat G →ₗ[ℂ] ℂ) (x : Γ) (f : SchwartzBruhat G)
    (hv : ∀ y : Γ, x ≠ y → L (C.compactCut (HeightChart.point y) f) = 0) (b : Γ → ℂ) :
    L (C.compactCut b f) = b x * L f := by
  obtain ⟨S, hx, he⟩ := heightMultiply_expansion C.linear C.loc C.origin f x
  have expand (a : Γ → ℂ) : C.compactCut a f =
      ∑ y ∈ S, a y • C.compactCut (HeightChart.point y) f := by
    refine (he a).trans (Finset.sum_congr rfl fun y _ => ?_)
    have ep : (fun z : Γ => if z = y then (1 : ℂ) else 0) = HeightChart.point y := by
      funext z
      by_cases h : z = y <;> simp [HeightChart.point, h]
    rw [ep]
    rfl
  have eval (a : Γ → ℂ) : L (C.compactCut a f) = a x * L (C.compactCut (HeightChart.point x) f) := by
    rw [expand a, map_sum, Finset.sum_eq_single_of_mem x hx]
    · rw [map_smul, smul_eq_mul]
    · intro y _ hy
      rw [map_smul, hv y hy.symm, smul_zero]
  have one : C.compactCut (fun _ => 1) f = f := by
    apply Subtype.ext
    funext g
    exact one_mul (f g)
  have h := eval (fun _ => 1)
  rw [one, one_mul] at h
  exact (eval b).trans (congrArg (b x * ·) h.symm)

/-- Waldspurger §6.4 (4) and the support assertion of (6) in the p-adic height charts. -/
theorem heightSupport : HeightSupportStatement.{u,v,w,t,r,q} := by
  constructor
  · intro G _ _ _ _ _ _ E _ _ Λ E' _ _ Γ C p ι σ _ _ J hΛ hΓ hd hc he
    -- Translate the integrand on a single ambient height slice.
    have vanish (X : Λ) (y : Γ) (f : SchwartzBruhat G) (hne : p X ≠ y) :
        (∫ μ, phase (-X) μ * J μ (C.compactCut (HeightChart.point y) f) ∂σ) = 0 := by
      let F := fun μ => phase (-X) μ * J μ (C.compactCut (HeightChart.point y) f)
      apply zero_of_phase_invariant hΓ (sub_ne_zero.mpr hne.symm)
      intro ν
      have shift (μ : RealTorus Λ) : F (ι ν + μ) = phase (y - p X) ν * F μ := by
        unfold F
        rw [add_comm (ι ν), phase_add, hd, map_neg, he, ← phase_sub_height]
        ac_rfl
      have h := integral_add_left_eq_self (μ := σ) F (ι ν)
      simp only [shift, integral_const_mul] at h
      exact h
    refine ⟨vanish, ?_⟩
    intro X b f
    -- Form the coefficient as a linear functional on all compact tests.
    have : CompactSpace (RealTorus Λ) := hΛ.compact
    have hint (g : SchwartzBruhat G) : Integrable (fun μ => phase (-X) μ * J μ g) σ :=
      ((phase_continuous (-X)).mul (hc g)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    let L : SchwartzBruhat G →ₗ[ℂ] ℂ :=
      { toFun := fun g => ∫ μ, phase (-X) μ * J μ g ∂σ
        map_add' := by
          intro g k
          simp only [map_add, mul_add]
          exact integral_add (hint g) (hint k)
        map_smul' := by
          intro a g
          change (∫ μ, phase (-X) μ * J μ (a • g) ∂σ) = a * ∫ μ, phase (-X) μ * J μ g ∂σ
          simp_rw [map_smul, smul_eq_mul, mul_left_comm _ a, integral_const_mul] }
    exact multiplier_of_slice_vanishing C L (p X) f (fun y => vanish X y f) b
  · intro M _ _ _ _ _ _ _ _ E _ _ Λ D κ O σ _ _ dm _ V _ _ ρ hρ A T hΛ hT
    constructor
    · intro X b φ
      let δ : Λ → ℂ := fun x => if x = X then 1 else 0
      have recover (ψ : SchwartzBruhat M) :
          (∫ μ, phase (-X) μ * T μ (O.compact.classOf ψ) ∂σ) =
            twistedDistribution dm ρ hρ A (D.compactCut δ ψ) := by
        simp_rw [hT]
        exact (heightCutoff σ hΛ D.linear D.loc D.origin dm ρ hρ A ψ).1 X
      have cut : D.compactCut δ (D.compactCut b φ) = b X • D.compactCut δ φ := by
        apply Subtype.ext
        funext m
        change δ (D.height m) * (b (D.height m) * φ m) = b X * (δ (D.height m) * φ m)
        by_cases hm : D.height m = X <;> simp [δ, hm]
      rw [recover, recover, cut, map_smul, smul_eq_mul]
    · intro q
      obtain ⟨φ, hφ⟩ := O.compact.kernel.mkQ_surjective q
      change O.compact.classOf φ = q at hφ
      rw [← hφ]
      obtain ⟨S, _, he⟩ := heightMultiply_expansion D.linear D.loc D.origin φ 0
      have expand (μ : RealTorus Λ) : T μ (O.compact.classOf φ) =
          ∑ x ∈ S, phase x μ * twistedDistribution dm ρ hρ A
            (heightMultiply D.linear D.loc D.origin (fun z => if z = x then 1 else 0) φ) := by
        rw [hT, imaginaryTrace_eq_heightMultiply, he, map_sum]
        simp only [map_smul, smul_eq_mul]
      simp_rw [expand]
      exact continuous_finsetSum _ fun x _ => (phase_continuous x).mul continuous_const

end Langlands.Stabilization.Local.WeightedPadic
