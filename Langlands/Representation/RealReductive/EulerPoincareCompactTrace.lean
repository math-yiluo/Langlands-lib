import Langlands.Analysis.CompactIntertwinerTraceProof
import Langlands.Representation.RealReductive.AdmissibleKFiniteSmooth

/-!
# Compact traces on Harish-Chandra intertwiners

For an admissible Hilbert representation, an intertwiner from a finite-dimensional
compact representation has image in the Harish-Chandra space. Passing to matrix
coordinates on the source applies the compact averaging trace formula to these
intertwiners.
-/

noncomputable section

open MeasureTheory Langlands.Analysis Langlands.Analysis.OperatorIdeals
open scoped Matrix

namespace Langlands.RealReductive

attribute [local instance] RealReductiveGroup.maximalCompactMeasurableSpace
  RealReductiveGroup.maximalCompactBorelSpace

set_option autoImplicit false

universe u v w z

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (R : RealReductiveGroup 𝔸 G) (V : HilbertRepresentation.{v, w} G)

local notation "K" => R.maximalCompact
local notation "H" => harishChandraSpace R V.toFrechet
local notation "σ" => V.action.comp R.maximalCompact.subtype

variable {X : Type z} [AddCommGroup X] [Module ℂ X] {d : ℕ}

private theorem toMatrix_mulVec_equivFun (b : Module.Basis (Fin d) ℂ X)
    (A : Module.End ℂ X) (x : Fin d → ℂ) :
    LinearMap.toMatrixAlgEquiv b A *ᵥ x = b.equivFun (A (b.equivFun.symm x)) := by
  have h := LinearMap.toMatrix_mulVec_repr b b A (b.equivFun.symm x)
  change LinearMap.toMatrixAlgEquiv b A *ᵥ (b.equivFun (b.equivFun.symm x)) =
    b.equivFun (A (b.equivFun.symm x)) at h
  simpa only [LinearEquiv.apply_symm_apply] using h

private def compactMatrixIntertwinersEquiv (hadm : IsAdmissibleLC V.action K)
    (ρ : Representation ℂ K H) (hρ : ∀ k x, (ρ k x).val = V.action (k : G) x.val)
    (α : Representation ℂ K X) (b : Module.Basis (Fin d) ℂ X) :
    α.IntertwiningMap ρ ≃ₗ[ℂ]
      intertwinersOf σ d ((LinearMap.toMatrixAlgEquiv b).toMonoidHom.comp α) := by
  let τ := (LinearMap.toMatrixAlgEquiv b).toMonoidHom.comp α
  let A (f : α.IntertwiningMap ρ) : (Fin d → ℂ) →ₗ[ℂ] V.Space :=
    (H).subtype ∘ₗ f.toLinearMap ∘ₗ b.equivFun.symm.toLinearMap
  let forward : α.IntertwiningMap ρ →ₗ[ℂ] intertwinersOf σ d τ :=
    { toFun := fun f => ⟨A f, by
        intro k x
        change (f (b.equivFun.symm (LinearMap.toMatrixAlgEquiv b (α k) *ᵥ x))).val =
          V.action (k : G) (f (b.equivFun.symm x)).val
        rw [toMatrix_mulVec_equivFun, LinearEquiv.symm_apply_apply, f.isIntertwining, hρ]⟩
      map_add' := fun f g => Subtype.ext (LinearMap.ext fun _ => rfl)
      map_smul' := fun c f => Subtype.ext (LinearMap.ext fun _ => rfl) }
  refine LinearEquiv.ofBijective forward ⟨?_, ?_⟩
  · intro f g h
    apply Representation.IntertwiningMap.ext
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    have he := congrArg (fun T : intertwinersOf σ d τ => T.val (b.equivFun x)) h
    change (f (b.equivFun.symm (b.equivFun x))).val =
      (g (b.equivFun.symm (b.equivFun x))).val at he
    change (f x).val = (g x).val
    simpa only [LinearEquiv.symm_apply_apply] using he
  · intro T
    have hmem (x : Fin d → ℂ) : T.val x ∈ H := by
      rw [harishChandraSpace_eq_kFiniteVectors R V.toFrechet hadm]
      change FiniteDimensional ℂ
        (Submodule.span ℂ (Set.range fun k : K => V.action (k : G) (T.val x)))
      apply Submodule.finiteDimensional_of_le (S₂ := T.val.range)
      apply Submodule.span_le.2
      rintro _ ⟨k, rfl⟩
      exact ⟨τ k *ᵥ x, T.property k x⟩
    let f : α.IntertwiningMap ρ :=
      { toLinearMap := T.val.codRestrict _ hmem ∘ₗ b.equivFun.toLinearMap
        isIntertwining' := fun k => by
          apply LinearMap.ext
          intro x
          apply Subtype.ext
          change T.val (b.equivFun (α k x)) =
            (ρ k ⟨T.val (b.equivFun x), hmem (b.equivFun x)⟩).val
          rw [hρ]
          change T.val (b.equivFun (α k x)) = V.action (k : G) (T.val (b.equivFun x))
          have he := toMatrix_mulVec_equivFun b (α k) (b.equivFun x)
          rw [LinearEquiv.symm_apply_apply] at he
          rw [← he]
          exact T.property k (b.equivFun x) }
    refine ⟨f, Subtype.ext (LinearMap.ext fun x => ?_)⟩
    change T.val (b.equivFun (b.equivFun.symm x)) = T.val x
    rw [LinearEquiv.apply_symm_apply]

/-- Compact averaging computes the trace of the twist on Harish-Chandra intertwiners. -/
theorem compactTrace_harishChandraIntertwiners [FiniteDimensional ℂ X]
    (hadm : IsAdmissibleLC V.action K)
    (ρ : Representation ℂ K H) (hρ : ∀ k x, (ρ k x).val = V.action (k : G) x.val)
    (α : Representation ℂ K X)
    (hα : ∀ (x : X) (l : Module.Dual ℂ X), Continuous fun k => l (α k x))
    (B : V.Space →L[ℂ] V.Space) (S : Module.End ℂ X)
    (C : Module.End ℂ (α.IntertwiningMap ρ))
    (hC : ∀ f x, (C f x).val = B (f (S x)).val) :
    FiniteDimensional ℂ (α.IntertwiningMap ρ) ∧
    ∃ T : V.Space →L[ℂ] V.Space, IsTraceClass T ∧
      operatorTrace T = LinearMap.trace ℂ _ C ∧
      ∀ x : V.Space,
        Integrable (fun k : K => LinearMap.trace ℂ X (α k⁻¹ ∘ₗ S) • V.action (k : G) (B x))
          R.maximalCompactHaar ∧
        T x = ∫ k : K, LinearMap.trace ℂ X (α k⁻¹ ∘ₗ S) • V.action (k : G) (B x)
          ∂R.maximalCompactHaar := by
  classical
  have := t2Space_group R
  let b := Module.finBasis ℂ X
  let τ := (LinearMap.toMatrixAlgEquiv b).toMonoidHom.comp α
  let M := LinearMap.toMatrixAlgEquiv b S
  let e := compactMatrixIntertwinersEquiv R V hadm ρ hρ α b
  change α.IntertwiningMap ρ ≃ₗ[ℂ] intertwinersOf σ _ τ at e
  have hτ : Continuous τ := by
    refine continuous_matrix fun i j => ?_
    change Continuous fun k => LinearMap.toMatrixAlgEquiv b (α k) i j
    simp only [LinearMap.toMatrixAlgEquiv_apply]
    exact hα (b j) (b.coord i)
  have : FiniteDimensional ℂ (intertwinersOf σ _ τ) :=
    finiteDimensional_intertwinersOf R V.toFrechet hadm _ τ hτ
  have he (f : α.IntertwiningMap ρ) (x : Fin (Module.finrank ℂ X) → ℂ) :
      (e f).val x = (f (b.equivFun.symm x)).val := rfl
  have hM (f : intertwinersOf σ _ τ) (x : Fin (Module.finrank ℂ X) → ℂ) :
      (e.conj C f).val x = B (f.val (M *ᵥ x)) := by
    rw [LinearEquiv.conj_apply_apply, he, hC]
    have hx : M *ᵥ x = b.equivFun (S (b.equivFun.symm x)) :=
      toMatrix_mulVec_equivFun b S x
    have h := he (e.symm f) (M *ᵥ x)
    simp only [LinearEquiv.apply_symm_apply, hx, LinearEquiv.symm_apply_apply] at h
    rw [hx]
    exact congrArg (fun y : V.Space => B y) h.symm
  obtain ⟨T, hT, htr, hInt⟩ := compactIntertwinerTrace R.maximalCompactHaar
    σ (continuous_action_maximalCompact R V.toFrechet) τ hτ B M (e.conj C) hM
  have hweight (k : K) :
      Matrix.trace (τ k⁻¹ * M) = LinearMap.trace ℂ X (α k⁻¹ ∘ₗ S) := by
    change Matrix.trace (LinearMap.toMatrixAlgEquiv b (α k⁻¹) *
      LinearMap.toMatrixAlgEquiv b S) = LinearMap.trace ℂ X (α k⁻¹ * S)
    rw [← map_mul, LinearMap.trace_eq_matrix_trace ℂ b]
    rfl
  simp_rw [hweight] at hInt
  exact ⟨Module.Finite.equiv e.symm, T, hT, htr.trans (LinearMap.trace_conj' C e), hInt⟩

end Langlands.RealReductive
