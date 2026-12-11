import Langlands.Analysis.OneParameterExponential
import Langlands.Representation.Archimedean.HighestWeightCyclicIntertwiner
import Langlands.Representation.RealReductive.FiniteDimensionalTensorCharacter
import Langlands.Representation.RealReductive.GlobalizationUniqueness
import Langlands.Representation.RealReductive.IdentityComponentDerivedCenter
import Langlands.Representation.RealReductive.KFiniteAnalytic

/-! # The finite-dimensional group action from its Lie action -/

noncomputable section

open Langlands.Analysis.OneParameter Langlands.Archimedean Langlands.LinearLieGroup
open scoped TensorProduct

set_option autoImplicit false

namespace Langlands.RealReductive.RealReductiveGroup

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v w

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] (R : RealReductiveGroup 𝔸 G)

variable (F : HilbertRepresentation.{v, w} G) [FiniteDimensional ℂ F.Space]

local notation "V" => harishChandraSpace R F.toFrechet

/-- Inclusion of the finite-dimensional Harish-Chandra space is an isomorphism. -/
def finiteDimensionalHarishChandraEquiv : V ≃ₗ[ℂ] F.Space :=
  LinearEquiv.ofBijective (V).subtype
    ⟨Subtype.val_injective, fun y => ⟨⟨y, by
      rw [R.harishChandraSpace_eq_top_of_finiteDimensional F]
      exact Submodule.mem_top⟩, rfl⟩⟩

@[simp]
theorem finiteDimensionalHarishChandraEquiv_apply (x : V) :
    R.finiteDimensionalHarishChandraEquiv F x = (x : F.toFrechet.Space) :=
  rfl

variable {R F}

local notation "e" => R.finiteDimensionalHarishChandraEquiv F

/-- The derived action on the Hilbert space, transported from the finite-dimensional
Harish-Chandra space. -/
def finiteDimensionalLieDerivative
    (d : R.complexLieAlgebra →ₗ⁅ℂ⁆ Module.End ℂ V)
    (X : R.lieAlgebra) : F.Space →L[ℂ] F.Space :=
  LinearMap.toContinuousLinearMap ((e).conj (d ((1 : ℂ) ⊗ₜ[ℝ] X)))

local notation "D" => finiteDimensionalLieDerivative (R := R) (F := F)

set_option maxHeartbeats 600000 in
/-- The finite-dimensional action of a group exponential is the operator
exponential of the transported Lie derivative. -/
theorem finiteDimensionalAction_exp {ρ : Representation ℂ R.maximalCompact V}
    {d : R.complexLieAlgebra →ₗ⁅ℂ⁆ Module.End ℂ V}
    (hHC : IsHarishChandraModuleOf R F.toFrechet ρ d)
    (X : R.lieAlgebra) : F.action (R.exp X) = NormedSpace.exp (D d X) := by
  let M (t : ℝ) := F.action (R.exp (t • X))
  let b := Module.finBasis ℂ F.Space
  let E : (F.Space →L[ℂ] F.Space) →ₗ[ℂ] (Fin (Module.finrank ℂ F.Space) → F.Space) :=
    LinearMap.pi fun i => (ContinuousLinearMap.apply ℂ F.Space (b i)).toLinearMap
  have hE : Function.Injective E := by
    intro A B h
    have hlin : A.toLinearMap = B.toLinearMap := by
      apply b.ext
      intro i
      exact congrFun (show E A = E B from h) i
    exact ContinuousLinearMap.ext fun x => LinearMap.congr_fun hlin x
  have hM : Continuous M := by
    apply (LinearMap.isClosedEmbedding_of_injective (LinearMap.ker_eq_bot.mpr hE)).isEmbedding
      |>.continuous_iff.mpr
    apply continuous_pi
    intro i
    change Continuous fun t : ℝ => F.action (R.exp (t • X)) (b i)
    exact F.continuous_action.comp
      ((R.continuous_exp.comp (continuous_id.smul continuous_const)).prodMk continuous_const)
  have hzero : M 0 = 1 := by simp [M, R.exp_zero]
  have hadd (s t : ℝ) : M (s + t) = M s * M t := by
    simp only [M, R.exp_add_smul, map_mul]
  obtain ⟨A, hA, -⟩ := exists_exp_of_continuous_add_mul M hM hzero hadd
  have hderiv : HasDerivAt M A 0 := by
    rw [funext hA]
    simpa using hasDerivAt_exp_smul_const (𝕂 := ℝ) A 0
  have hAD : A = D d X := by
    apply ContinuousLinearMap.ext
    intro x
    obtain ⟨y, rfl⟩ := (e).surjective x
    have h₁ := ((ContinuousLinearMap.apply ℂ F.Space ((e) y)).restrictScalars ℝ).hasFDerivAt
      |>.comp_hasDerivAt 0 hderiv
    have h₂ := hasDerivAt_action_exp_smul F (hasLieDerivativeFrechet_dπ hHC X y) 0
    apply h₁.unique
    change HasDerivAt (fun t : ℝ => F.action (R.exp (t • X)) (y : F.toFrechet.Space))
      ((e) (d ((1 : ℂ) ⊗ₜ[ℝ] X) ((e).symm ((e) y)))) 0
    rw [LinearEquiv.symm_apply_apply]
    rw [zero_smul, R.exp_zero, map_one] at h₂
    exact h₂
  simpa only [M, hAD, one_smul] using hA 1

set_option maxHeartbeats 600000 in
/-- In a connected group every nonzero vector of a finite-dimensional
irreducible Hilbert representation is cyclic for its Lie algebra action. -/
theorem finiteDimensionalCyclicLieSubmodule_eq_top [ConnectedSpace G]
    {ρ : Representation ℂ R.maximalCompact V}
    {d : R.complexLieAlgebra →ₗ⁅ℂ⁆ Module.End ℂ V}
    (hF : F.IsIrreducible) (hHC : IsHarishChandraModuleOf R F.toFrechet ρ d)
    {x : V} (hx : x ≠ 0) : cyclicLieSubmodule d x = ⊤ := by
  let W : Submodule ℂ F.Space := Submodule.map (e).toLinearMap (cyclicLieSubmodule d x)
  have hW : W ≠ ⊥ := by
    intro h
    have hxW : (e) x ∈ W := ⟨x, mem_cyclicLieSubmodule d x, rfl⟩
    rw [h, Submodule.mem_bot] at hxW
    exact hx ((e).injective (hxW.trans (map_zero _).symm))
  have hexp (X : R.lieAlgebra) : ∀ y ∈ W, F.action (R.exp X) y ∈ W := by
    intro y hy
    have hD (z : F.Space) (hz : z ∈ W) : D d X z ∈ W := by
      obtain ⟨p, hp, rfl⟩ := hz
      refine ⟨d ((1 : ℂ) ⊗ₜ[ℝ] X) p, cyclicLieSubmodule_stable d x _ hp, ?_⟩
      change (e) (d ((1 : ℂ) ⊗ₜ[ℝ] X) p) =
        (e) (d ((1 : ℂ) ⊗ₜ[ℝ] X) ((e).symm ((e) p)))
      rw [LinearEquiv.symm_apply_apply]
    have hpow (m : ℕ) : ((D d X) ^ m) y ∈ W := by
      induction m with
      | zero => simpa using hy
      | succ m ih =>
        rw [pow_succ']
        exact hD _ ih
    rw [finiteDimensionalAction_exp hHC]
    let ev := ContinuousLinearMap.apply ℂ F.Space y
    change ev (NormedSpace.exp (D d X)) ∈ W
    rw [NormedSpace.exp_eq_tsum ℂ,
      ev.map_tsum (NormedSpace.expSeries_summable' (𝕂 := ℂ) (D d X))]
    exact tsum_mem W.closed_of_finiteDimensional fun n => W.smul_mem _ (hpow n)
  let H : Subgroup G :=
    { carrier := {g | (∀ z ∈ W, F.action g z ∈ W) ∧ (∀ z ∈ W, F.action g⁻¹ z ∈ W)}
      one_mem' := by simp
      mul_mem' := by
        rintro a b ⟨ha, ha'⟩ ⟨hb, hb'⟩
        refine ⟨fun z hz => ?_, fun z hz => ?_⟩
        · rw [map_mul, mul_apply_eq_comp]
          exact ha _ (hb _ hz)
        · rw [mul_inv_rev, map_mul, mul_apply_eq_comp]
          exact hb' _ (ha' _ hz)
      inv_mem' := by
        rintro g ⟨hg, hg'⟩
        simpa only [Set.mem_ofPred_eq, inv_inv] using And.intro hg' hg }
  have hgen : Subgroup.closure (Set.range R.exp) ≤ H := by
    rw [Subgroup.closure_le]
    rintro _ ⟨X, rfl⟩
    exact ⟨hexp X, R.exp_neg X ▸ hexp (-X)⟩
  have hstable (g : G) : ∀ y ∈ W, F.action g y ∈ W := by
    have hg : g ∈ Subgroup.connectedComponentOfOne G := by
      change g ∈ connectedComponent (1 : G)
      simp
    exact (hgen (R.connectedComponentOfOne_le_closure_range_exp hg)).1
  exact (Submodule.map_eq_top_iff («e» := e)).mp
    ((hF.2 W W.closed_of_finiteDimensional hstable).resolve_left hW)

end Langlands.RealReductive.RealReductiveGroup
