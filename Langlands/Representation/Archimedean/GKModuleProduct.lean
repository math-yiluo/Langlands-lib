import Langlands.Representation.Archimedean.GKModule
import Langlands.Representation.Archimedean.HarishChandraPair
import Mathlib.Analysis.Calculus.Deriv.Add

/-! # Products of Harish-Chandra modules -/

noncomputable section

set_option autoImplicit false

namespace Langlands.Archimedean

attribute [local instance 100] LieRing.ofAssociativeRing

variable {K L V W : Type*} [Group K] [TopologicalSpace K] [LieRing L] [LieAlgebra ℂ L]
  [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  {ρ : Representation ℂ K V} {σ : Representation ℂ K W}
  (π : L →ₗ⁅ℂ⁆ Module.End ℂ V) (τ : L →ₗ⁅ℂ⁆ Module.End ℂ W)

/-- The coordinatewise Lie action on a binary product. -/
def gkProductLie : L →ₗ⁅ℂ⁆ Module.End ℂ (V × W) where
  toFun X := (π X).prodMap (τ X)
  map_add' X Y := by
    apply LinearMap.ext
    intro z
    simp [LinearMap.prodMap_apply]
  map_smul' c X := by
    apply LinearMap.ext
    intro z
    simp [LinearMap.prodMap_apply]
  map_lie' {X Y} := by
    apply LinearMap.ext
    intro z
    simp [LieRing.of_associative_ring_bracket, LinearMap.prodMap_apply]

@[simp]
theorem gkProductLie_apply (X : L) (v : V × W) :
    gkProductLie π τ X v = (π X v.1, τ X v.2) :=
  rfl

omit [TopologicalSpace K] in
theorem finiteVector_prod {v : V} {w : W}
    (hv : FiniteVectors.IsFiniteVector ρ v) (hw : FiniteVectors.IsFiniteVector σ w) :
    FiniteVectors.IsFiniteVector (ρ.prod σ) (v, w) := by
  let M := FiniteVectors.orbitSpan ρ v
  let N := FiniteVectors.orbitSpan σ w
  let : Module.Finite ℂ M := hv
  let : Module.Finite ℂ N := hw
  let : Module.Finite ℂ (M.prod N) :=
    Module.Finite.of_injective (Submodule.prodEquiv M N).toLinearMap
      (Submodule.prodEquiv M N).injective
  apply Submodule.finiteDimensional_of_le (S₂ := M.prod N)
  apply Submodule.span_le.mpr
  rintro _ ⟨k, rfl⟩
  exact ⟨FiniteVectors.action_mem_orbitSpan ρ k v, FiniteVectors.action_mem_orbitSpan σ k w⟩

/-- The coordinatewise compact and Lie actions on the product satisfy the
Harish-Chandra module axioms. -/
theorem HarishChandraPair.IsGKModule.prod (P : HarishChandraPair K L)
    (hρ : P.IsGKModule ρ π) (hσ : P.IsGKModule σ τ) :
    P.IsGKModule (ρ.prod σ) (gkProductLie π τ) := by
  have he (ℓ : V × W →ₗ[ℂ] ℂ) (z : V × W) :
      ℓ z = (ℓ.comp (LinearMap.inl ℂ V W)) z.1 + (ℓ.comp (LinearMap.inr ℂ V W)) z.2 := by
    change ℓ z = ℓ (z.1, 0) + ℓ (0, z.2)
    rw [← map_add]
    simp
  refine ⟨fun z => finiteVector_prod (hρ.1 z.1) (hσ.1 z.2), ?_, ?_, ?_⟩
  · intro z ℓ
    simp_rw [he ℓ]
    exact (hρ.2.1 z.1 _).add (hσ.2.1 z.2 _)
  · intro γ X hγ z ℓ
    simp_rw [he ℓ]
    exact (hρ.2.2.1 γ X hγ z.1 _).add (hσ.2.2.1 γ X hγ z.2 _)
  · intro k X z
    exact Prod.ext (hρ.2.2.2 k X z.1) (hσ.2.2.2 k X z.2)

/-- A product of two admissible compact actions is admissible. -/
theorem IsAdmissibleGKModule.prod (hρ : IsAdmissibleGKModule ρ) (hσ : IsAdmissibleGKModule σ) :
    IsAdmissibleGKModule (ρ.prod σ) := by
  intro d a ha
  let : Module.Finite ℂ (gkIntertwiners ρ d a) := hρ d a ha
  let : Module.Finite ℂ (gkIntertwiners σ d a) := hσ d a ha
  let T : gkIntertwiners (ρ.prod σ) d a →ₗ[ℂ] gkIntertwiners ρ d a × gkIntertwiners σ d a :=
    { toFun := fun f =>
        (⟨(LinearMap.fst ℂ V W).comp f.val, fun k x => congrArg Prod.fst (f.prop k x)⟩,
         ⟨(LinearMap.snd ℂ V W).comp f.val, fun k x => congrArg Prod.snd (f.prop k x)⟩)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  apply Module.Finite.of_injective T
  intro f g h
  apply Subtype.ext
  apply LinearMap.ext
  intro x
  exact Prod.ext (congrArg (fun y => y.1.val x) h) (congrArg (fun y => y.2.val x) h)

end Langlands.Archimedean
