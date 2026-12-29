import Langlands.Stabilization.Spectral.AdelicCompactTypes

/-! # A common image bound from the left type of adelic tests -/

noncomputable section
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
open Langlands.Global Langlands.GroupScheme Langlands.Stabilization.Spectral Langlands.TraceFormula

namespace Langlands.Stabilization.Local.TypeImage

universe v

variable {C : Type} [Group C] [TopologicalSpace C]

/-- The span of the matrices of a compact type, with its distinguished generators. -/
abbrev matrixSpan (τ : CompactTypeData C) :=
  (Finsupp.linearCombination ℂ (fun k => τ.representation k)).range

/-- The generator at a group element. -/
def gen (τ : CompactTypeData C) (k : C) : matrixSpan τ :=
  (Finsupp.linearCombination ℂ (fun l => τ.representation l)).rangeRestrict
    (Finsupp.single k 1)

/-- Intertwiners from the matrix span, with the left action specified on generators. -/
def copies {F : Type} [Field F] [NumberField F]
    {M : GroupScheme (Spec (CommRingCat.of F))} [IsAffine M.X.left]
    [LocallyOfFiniteType M.X.hom] {D : AdelicTwist F M}
    (π : AdelicOmegaRep.{0,v} D) (j : C →* AdelicGroupPoints F M) (τ : CompactTypeData C) :
    Submodule ℂ (matrixSpan τ →ₗ[ℂ] π.V) where
  carrier := {u | ∀ k l, u (gen τ (k * l)) = π.rho (j k) (u (gen τ l))}
  zero_mem' := by intro k l; simp
  add_mem' := by
    intro u w hu hw k l
    simp only [LinearMap.add_apply, hu k l, hw k l, map_add]
  smul_mem' := by
    intro c u hu k l
    simp only [LinearMap.smul_apply, hu k l, map_smul]

/-- Admissibility for one finite-dimensional source bounds the images of all
twisted operators whose tests have the specified left type. -/
def Statement : Prop :=
  ∀ {F : Type} [Field F] [NumberField F]
    {M : GroupScheme (Spec (CommRingCat.of F))} [IsAffine M.X.left]
    [LocallyOfFiniteType M.X.hom] {D : AdelicTwist F M}
    (π : AdelicOmegaRep.{0,v} D) {K : Type} [Group K] [TopologicalSpace K]
    (j : K →* AdelicGroupPoints F M) (τ : CompactTypeData K),
    FiniteDimensional ℂ (copies π j τ) →
    ∃ W : Submodule ℂ π.core, FiniteDimensional ℂ W ∧
      Module.finrank ℂ W ≤ Module.finrank ℂ (copies π j τ) ∧
      ∀ f : D.Test, f.val ∈ τ.span (TestTypes.leftAction j) →
        (π.twistedOperator f).val.range ≤ W

#check copies
#check Statement

end Langlands.Stabilization.Local.TypeImage
