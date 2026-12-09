import Langlands.Representation.Archimedean.HarishChandraCompactFiniteGrading
import Langlands.Representation.Archimedean.PolynomialIntertwiningGrowth
import Mathlib.LinearAlgebra.SymmetricAlgebra.Basis
import Mathlib.LinearAlgebra.TensorProduct.Basis

/-! # Polynomial compact multiplicities of irreducible unitary representations -/

open Function Langlands.Algebra Langlands.Algebra.PolynomialRepresentation
  Langlands.Algebra.UniversalEnveloping Langlands.Geometry.Manifold MeasureTheory
open scoped ContDiff Manifold TensorProduct Topology

set_option autoImplicit false

namespace Langlands.Archimedean.IrreducibleUnitaryHilbertRepresentation

private theorem equivMvPolynomial_symm_induced {J L κ : Type*} [Group J]
    [AddCommGroup L] [Module ℂ L] (c : Module.Basis κ ℂ L) (τ : Representation ℂ J L)
    (k : J) (p : MvPolynomial κ ℂ) :
    (SymmetricAlgebra.equivMvPolynomial c).symm (induced c τ k p) =
      SymmetricAlgebra.lift ((SymmetricAlgebra.ι ℂ L).comp (τ k))
        ((SymmetricAlgebra.equivMvPolynomial c).symm p) := by
  let e := SymmetricAlgebra.equivMvPolynomial c
  have hg : e.symm.toLinearMap.comp (generator c) = SymmetricAlgebra.ι ℂ L :=
    c.ext fun i ↦ by
      simp only [e, LinearMap.comp_apply, AlgEquiv.toLinearMap_apply, generator_basis,
        SymmetricAlgebra.equivMvPolynomial_symm_X]
  have h : e.symm.toAlgHom.comp (algebraMapAt c τ k) =
      (SymmetricAlgebra.lift ((SymmetricAlgebra.ι ℂ L).comp (τ k))).comp e.symm.toAlgHom := by
    apply MvPolynomial.algHom_ext
    intro i
    simp only [e, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, algebraMapAt, MvPolynomial.aeval_X,
      SymmetricAlgebra.equivMvPolynomial_symm_X, SymmetricAlgebra.lift_ι_apply, LinearMap.comp_apply]
    exact DFunLike.congr_fun hg (τ k (c i))
  exact DFunLike.congr_fun h p

section SymmetricModule

variable {J L V κ : Type*} [AddCommGroup L] [Module ℂ L] [AddCommGroup V] [Module ℂ V]
  (c : Module.Basis κ ℂ L) (Φ : SymmetricAlgebra ℂ L →ₐ[ℂ] Module.End ℂ V)

local notation "S" => SymmetricAlgebra ℂ L
local notation "P" => MvPolynomial κ ℂ

/-- Polynomial scalars on a module with a symmetric algebra action, expressed in basis
coordinates. -/
noncomputable abbrev symmetricPolynomialModule : Module P V :=
  Module.compHom V (Φ.comp (SymmetricAlgebra.equivMvPolynomial c).symm.toAlgHom).toRingHom

include c in
private theorem hasPolynomialIntertwiningGrowth_of_symmetric_module
    {X ι : Type*} [AddCommGroup X] [Module ℂ X] [Fintype ι] [Fintype κ]
    [Group J] [TopologicalSpace J] [IsTopologicalGroup J] [CompactSpace J]
    (b : Module.Basis ι ℂ X) (ρ : Representation ℂ J X)
    (τ : Representation ℂ J L) (γ : Representation ℂ J V)
    (hρ : ∀ (v : X) (l : X →ₗ[ℂ] ℂ), Continuous fun k ↦ l (ρ k v))
    (hτ : ∀ (v : L) (l : L →ₗ[ℂ] ℂ), Continuous fun k ↦ l (τ k v))
    (hγ : Langlands.Representation.HasContinuousFiniteOrbits γ)
    (hadm : IsAdmissibleGKModule γ)
    (hfin : letI : Module S V := Module.compHom V Φ.toRingHom; Module.Finite S V)
    (hcov : ∀ (k : J) (p : S) (v : V), γ k (Φ p v) =
      Φ (SymmetricAlgebra.lift ((SymmetricAlgebra.ι ℂ L).comp (τ k)) p) (γ k v)) :
    HasPolynomialIntertwiningGrowth b ρ γ := by
  let e := SymmetricAlgebra.equivMvPolynomial c
  let : Module S V := Module.compHom V Φ.toRingHom
  let : Module.Finite S V := hfin
  let : Module P V := symmetricPolynomialModule c Φ
  let Ψ := Φ.comp e.symm.toAlgHom
  let : IsScalarTower ℂ P V := ⟨fun z p v ↦ by
    change Ψ (z • p) v = z • Ψ p v
    rw [map_smul, LinearMap.smul_apply]⟩
  let f : V →ₛₗ[e.toRingHom] V :=
    { toFun := id
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun r v ↦ by
        change Φ r v = Φ (e.symm (e r)) v
        rw [AlgEquiv.symm_apply_apply] }
  let : Module.Finite P V := Module.Finite.of_surjective f (show Surjective id from surjective_id)
  refine hasPolynomialIntertwiningGrowth_of_admissible_module b ρ c τ γ hρ hτ hγ ?_ hadm
  intro k p v
  change γ k (Φ (e.symm p) v) = Φ (e.symm (induced c τ k p)) (γ k v)
  rw [equivMvPolynomial_symm_induced c τ k p]
  exact hcov k (e.symm p) v

end SymmetricModule

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [I.Boundaryless]
  {G : Type*} [Group G] [TopologicalSpace G] [ChartedSpace H G] [LieGroup I ∞ G]
  {K : Subgroup G} (π : IrreducibleUnitaryHilbertRepresentation G K)

private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E
private local instance : LieGroup I (minSmoothness ℝ 3) G := LieGroup.of_le (n := ∞) (by simp)

attribute [local instance 100] LieRing.ofAssociativeRing

local notation "𝔤" => GroupLieAlgebra I G
local notation "𝔤ℂ" => ℂ ⊗[ℝ] 𝔤
local notation "α" => π.compactFiniteEnvelopingAction I
variable [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] [CompactSpace K]
  (ν : Measure K) [IsProbabilityMeasure ν] [ν.IsHaarMeasure]
  (μ : Measure G) [μ.IsHaarMeasure]
  {X ι : Type*} [AddCommGroup X] [Module ℂ X] [Fintype ι]
  (b : Module.Basis ι ℂ X) (ρ : Representation ℂ K X)

set_option maxHeartbeats 2400000 in
set_option synthInstance.maxHeartbeats 160000 in
include I ν μ in
/-- Polynomial compact multiplicity bounds hold for any finite-dimensional generating
representation with continuous coefficients. -/
theorem hasPolynomialIntertwiningGrowth_restrictToCompact [Finite (ConnectedComponents G)]
    (hρ : ∀ (v : X) (l : X →ₗ[ℂ] ℂ), Continuous fun k ↦ l (ρ k v)) :
    HasPolynomialIntertwiningGrowth b ρ π.restrictToCompact := by
  let : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  obtain ⟨W, hW, hgen⟩ := π.exists_finiteDimensional_compactSubmodule_spans I ν μ
  let : FiniteDimensional ℂ W.toSubmodule := hW
  let b₀ : Module.Basis (Fin (Module.finrank ℝ E)) ℝ 𝔤 := Module.finBasis ℝ E
  let c := b₀.baseChange ℂ
  let F := moduleFiltration 𝔤ℂ α W.toSubmodule
  let A := FilteredModule.Graded F
  let : AddCommGroup A := inferInstanceAs (AddCommGroup (FilteredModule.Graded F))
  let : Module ℂ A := inferInstanceAs (Module ℂ (FilteredModule.Graded F))
  let γ : Representation ℂ K A := π.compactFiniteGradedAction I W
  let e := π.compactFiniteGradedEquiv I ν μ W hgen
  have hγ : Langlands.Representation.HasContinuousFiniteOrbits γ :=
    (π.hasContinuousFiniteOrbits_compactFiniteSmoothAction I ν μ).of_equiv (σ := γ) e
  have hadm : IsAdmissibleGKModule γ :=
    (π.isAdmissibleGKModule_compactFiniteSmoothAction I).of_injective
      e.symm.toIntertwiningMap e.symm.toLinearEquiv.injective
  let Φ : SymmetricAlgebra ℂ 𝔤ℂ →ₐ[ℂ] Module.End ℂ A :=
    moduleSymmetricAction (L := 𝔤ℂ) α W.toSubmodule
  have h : HasPolynomialIntertwiningGrowth b ρ γ :=
    hasPolynomialIntertwiningGrowth_of_symmetric_module c Φ b ρ (complexCompactAdjoint I K) γ hρ
      (continuous_complexCompactAdjoint_coefficient I) hγ hadm
      (finite_moduleSymmetricModule (L := 𝔤ℂ) α W.toSubmodule)
      (π.compactFiniteGradedAction_symmetric I W)
  let f := (π.compactFiniteSmoothEquiv I ν μ).symm
  exact HasPolynomialIntertwiningGrowth.of_finitePart b ρ
    (HasPolynomialIntertwiningGrowth.of_injective b ρ h
      (e.toIntertwiningMap.comp f.toIntertwiningMap)
      (e.toLinearEquiv.injective.comp f.toLinearEquiv.injective))

end Langlands.Archimedean.IrreducibleUnitaryHilbertRepresentation
