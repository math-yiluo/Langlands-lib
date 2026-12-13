import Langlands.Representation.RealReductive.ConnectedCompactCartan
import Langlands.Representation.RealReductive.KTypeDifferential
import Langlands.Representation.RealReductive.CompactCartanLowestKTypeTensor

/-! # Recovering the compact action from its differential -/

noncomputable section
set_option autoImplicit false
open scoped TensorProduct
open Langlands.Archimedean Langlands.LinearLieGroup

namespace Langlands.RealReductive.RealReductiveGroup

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v w s
variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] {R : RealReductiveGroup A G}
  {𝔱 : LieSubalgebra ℝ R.lieAlgebra}
  {V : Type w} [AddCommGroup V] [Module ℂ V] {W : Type s} [AddCommGroup W] [Module ℂ W]

private theorem dual_ode_zero [FiniteDimensional ℂ V] (T : Module.End ℂ V)
    (f : ℝ → V →ₗ[ℂ] ℂ) (h0 : ∀ x, f 0 x = 0)
    (hd : ∀ t x, HasDerivAt (fun s => f s x) (f t (T x)) t) : ∀ x, f 1 x = 0 := by
  have h : ⊤ ≤ (f 1).ker := by
    rw [← T.iSup_maxGenEigenspace_eq_top]
    apply iSup_le
    intro a x hx
    obtain ⟨n, hn⟩ := (T.mem_maxGenEigenspace a x).mp hx
    clear hx
    suffices ∀ t, f t x = 0 from this 1
    induction n generalizing x with
    | zero =>
      simp only [pow_zero, Module.End.one_apply] at hn
      simp [hn]
    | succ n ih =>
      rw [pow_succ, Module.End.mul_apply] at hn
      have hx' (t : ℝ) : f t (T x) = a * f t x := by
        simpa only [LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply, map_sub,
          map_smul, smul_eq_mul, sub_eq_zero] using ih hn t
      let g (t : ℝ) := Complex.exp ((t : ℂ) * -a) * f t x
      have hg (t : ℝ) : HasDerivAt g 0 t := by
        have he : HasDerivAt (fun s : ℝ => Complex.exp ((s : ℂ) * -a))
            (Complex.exp ((t : ℂ) * -a) * (1 * -a)) t :=
          ((hasDerivAt_id t).ofReal_comp.mul_const (-a)).cexp
        convert he.mul (hd t x) using 1
        rw [hx']; ring
      intro t
      have heq : g t = g 0 := is_const_of_deriv_eq_zero (fun r => (hg r).differentiableAt)
        (fun r => (hg r).deriv) t 0
      simpa [g, h0, Complex.exp_ne_zero] using heq
  exact fun x => h (Submodule.mem_top : x ∈ (⊤ : Submodule ℂ V))

local notation "K" => R.maximalCompact
local notation "L" => R.kAlgebra


section
attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace

private theorem exists_trace_curve [ConnectedSpace G] (ht : R.IsCompactCartan 𝔱) (k : K) :
    ∃ (γ : ℝ → K) (Y : L), R.IsPairTangent γ Y ∧ γ 1 = k ∧
      ∀ s t : ℝ, γ (s + t) = γ s * γ t := by
  let e := R.fullSliceEquiv (R.zeroGroup_eq_top_of_isCompactCartan ht)
  have : ConnectedSpace R.zeroGroup := e.symm.surjective.connectedSpace e.symm.continuous
  obtain ⟨Z, hZ, he⟩ := subset_expUnit_image_of_isCompact
    R.isInvariantPositiveForm_compactToUnits_range le_rfl R.isCompact_compactToUnits_range
    R.isConnected_compactToUnits_range (show R.compactToUnits k ∈ R.compactToUnits.range from ⟨k, rfl⟩)
  change Z ∈ R.compactLieAlgebra at hZ
  rw [R.compactLieAlgebra_eq_map_realKAlgebra] at hZ
  obtain ⟨X, hX, rfl⟩ := hZ
  have hY : (1 : ℂ) ⊗ₜ[ℝ] X ∈ R.kAlgebra.toSubmodule := by
    rw [R.kAlgebra_toSubmodule]
    exact Submodule.tmul_mem_baseChange_of_mem _ hX
  refine ⟨R.maximalCompactOneParameter hX, ⟨_, hY⟩, R.isPairTangent_maximalCompactOneParameter hX,
    Subtype.ext (R.toUnits_injective ?_), fun s t => Subtype.ext (R.exp_add_smul X s t)⟩
  change R.toUnits (R.exp ((1 : ℝ) • X)) = R.toUnits (k : G)
  rw [one_smul, R.toUnits_exp]
  exact he
end

theorem hasDerivAt_trace_curve
    {σ : Representation ℂ K V} {δ : L →ₗ⁅ℂ⁆ Module.End ℂ V}
    (hσ : R.IsKTypeDifferential (E := V) σ δ)
    {γ : ℝ → K} {Y : L} (htan : R.IsPairTangent γ Y)
    (hγ : ∀ s t : ℝ, γ (s + t) = γ s * γ t) (ℓ : V →ₗ[ℂ] ℂ) (t : ℝ) (x : V) :
    HasDerivAt (fun s => ℓ (σ (γ s) x)) (ℓ (σ (γ t) (δ Y x))) t := by
  have h := hσ.2 γ Y htan x (ℓ ∘ₗ σ (γ t))
  rw [← sub_self t] at h
  refine (h.comp_sub_const t t).congr_of_eventuallyEq (Filter.Eventually.of_forall fun s => ?_)
  simp only [LinearMap.comp_apply]
  rw [← Module.End.mul_apply, ← map_mul, ← hγ, add_sub_cancel]

theorem IsKTypeDifferential.irreducible_lie [ConnectedSpace G] (ht : R.IsCompactCartan 𝔱)
    {σ : Representation ℂ K V} {δ : L →ₗ⁅ℂ⁆ Module.End ℂ V}
    [FiniteDimensional ℂ V] [Nontrivial V] (hσ : R.IsKTypeDifferential (E := V) σ δ)
    (hirr : ∀ U : Submodule ℂ V, (∀ k, ∀ x ∈ U, σ k x ∈ U) → U = ⊥ ∨ U = ⊤) :
    IsIrreducibleLieRepresentation δ := by
  refine ⟨inferInstance, fun U hU => hirr U ?_⟩
  intro k x hx
  obtain ⟨γ, Y, htγ, rfl, hγ⟩ := exists_trace_curve ht k
  rw [← Submodule.Quotient.mk_eq_zero, ← Module.forall_dual_apply_eq_zero_iff ℂ]
  intro ℓ
  let m := ℓ ∘ₗ U.mkQ
  let f (t : ℝ) := m ∘ₗ σ (γ t) ∘ₗ U.subtype
  refine dual_ode_zero ((δ Y).restrict (hU Y)) f ?_ (fun t x =>
    hasDerivAt_trace_curve hσ htγ hγ m t x) ⟨x, hx⟩
  intro x
  change ℓ (U.mkQ (σ (γ 0) x)) = 0
  rw [htγ.1, map_one, Module.End.one_apply, Submodule.mkQ_apply,
    (Submodule.Quotient.mk_eq_zero U).mpr x.2, map_zero]

theorem IsKTypeDifferential.intertwine [ConnectedSpace G] (ht : R.IsCompactCartan 𝔱)
    {σ : Representation ℂ K V} {δ : L →ₗ⁅ℂ⁆ Module.End ℂ V}
    {τ : Representation ℂ K W} {ε : L →ₗ⁅ℂ⁆ Module.End ℂ W}
    [FiniteDimensional ℂ V] (hσ : R.IsKTypeDifferential (E := V) σ δ) (hτ : R.IsKTypeDifferential (E := W) τ ε)
    (j : V →ₗ[ℂ] W) (hj : ∀ X x, j (δ X x) = ε X (j x)) (k : K) (x : V) :
    j (σ k x) = τ k (j x) := by
  obtain ⟨γ, Y, htγ, rfl, hγ⟩ := exists_trace_curve ht k
  rw [← sub_eq_zero, ← Module.forall_dual_apply_eq_zero_iff ℂ]
  intro ℓ
  let f (t : ℝ) := ℓ ∘ₗ (j ∘ₗ σ (γ t) - τ (γ t) ∘ₗ j)
  refine dual_ode_zero (δ Y) f ?_ ?_ x
  · intro y
    simp [f, htγ.1]
  · intro t y
    simp only [f, LinearMap.comp_apply, LinearMap.sub_apply, map_sub, hj]
    exact
      (hasDerivAt_trace_curve hσ htγ hγ (ℓ ∘ₗ j) t y).sub
        (hasDerivAt_trace_curve hτ htγ hγ ℓ t (j y))

end Langlands.RealReductive.RealReductiveGroup
