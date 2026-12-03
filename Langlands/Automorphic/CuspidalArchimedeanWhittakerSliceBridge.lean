import Langlands.Automorphic.AdelicHilbertCoordinateActions
import Langlands.Automorphic.CuspidalMixedSliceTensorBridge
import Langlands.Automorphic.CuspidalMixedArchimedeanSliceComparison

/-! # From Hilbert slice comparison to the mixed tensor comparison -/

noncomputable section
open NumberField
open scoped Classical ContDiff Manifold Matrix.Norms.Operator TensorProduct
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 50000
set_option Elab.async false

namespace Langlands.Automorphic

open Langlands.Global RankinSelbergGlobal RankinSelbergGlobal.ArchimedeanWhittakerRegularity
open Langlands.Archimedean MixedSmooth CuspidalFixedSmoothDensity OperatorDeterminantSlice
open Langlands.HarmonicAnalysis InfinitePlaceFamily
universe u uV uX uZ
attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance] regRationalAddCommGroup regContinuousAddCommGroup regSmoothAddCommGroup
  regFormsAddCommGroup regStableAddCommGroup regRealizationAddCommGroup

private def SliceRestrictionsProportional
    {Z : Type uZ} {V : Type uV} {W : Type uX} [AddCommGroup Z] [Module ℂ Z]
    [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    (S : Z →ₗ[ℂ] V) (j : V →ₗ[ℂ] W) (P : (W →ₗ[ℂ] ℂ) → Prop) : Prop :=
  ∀ (ℓ₀ ℓ₁ : W →ₗ[ℂ] ℂ), P ℓ₀ → P ℓ₁ →
    let L := j.comp S
    ℓ₀.comp L ≠ 0 → ∃ c : ℂ, ℓ₁.comp L = c • ℓ₀.comp L

section SliceRestriction

variable {F : Type u} [Field F] [NumberField F] {r : ℕ}
  {V : Type uV} [AddCommGroup V] [Module ℂ V] {X : Type uX}
  {ρ : Representation ℂ (FiniteAdelicGL F (r + 1)) V}
  {κ : Representation ℂ (standardInfiniteCompact F (r + 1)) V}
  {D : X → Module.End ℂ V} {b : OperatorUnitaryFormCore ρ κ D}
  (B : OperatorUnitaryFormCore.AdelicCompletion b)

private theorem indexedSliceComparison_of_intertwiner
    {Z : Type uZ} [AddCommGroup Z] [Module ℂ Z] (S : Z →ₗ[ℂ] V)
    (h : B.HasIndexedWhittakerSliceComparison S)
    (σ : FiniteAdelicGL F (r + 1) →* (b.HilbertCompletion →L[ℂ] b.HilbertCompletion))
    (π : ArchimedeanGL F (r + 1) →* (b.HilbertCompletion →L[ℂ] b.HilbertCompletion))
    (cm : ∀ g d w, π g (σ d w) = σ d (π g w))
    (hσ : σ = finiteHilbertAction F (r + 1) B.action)
    (hπ : π = infiniteHilbertAction F (r + 1) B.action)
    (ψ : UnitaryAdditiveCharacter (Adeles F)) (hψ : IsStandardAdditiveCharacter F ψ.complex)
    (j : ρ.IntertwiningMap
      (MixedSmooth.finiteRepresentation (A := ArchimedeanMatrix F (r + 1)) σ π cm))
    (hj : ∀ v, (j v).val.val = b.toHilbert v) :
    SliceRestrictionsProportional S j.toLinearMap
      (IsMixedWhittakerFunctional (r := r) ψ.complex σ π cm) := by
  subst σ
  subst π
  intro ℓ₀ ℓ₁ h₀ h₁ L hn
  set_option backward.isDefEq.respectTransparency true in
    exact h ψ.complex hψ j.toLinearMap hj ℓ₀ ℓ₁ h₀ h₁ hn

end SliceRestriction

private theorem hasArchimedeanWhittakerSliceComparison_of_sliceRestrictions
    {F : Type u} [Field F] [NumberField F] [CompactSpace (AdeleQuotient F)] {r : ℕ}
    (T : CuspidalOperatorRealization F r)
    {E : Type uV} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (σ : FiniteAdelicGL F (r + 1) →* (E →L[ℂ] E))
    (π : ArchimedeanGL F (r + 1) →* (E →L[ℂ] E))
    (cm : ∀ g d w, π g (σ d w) = σ d (π g w))
    (j : T.realization.finiteRepresentation.IntertwiningMap
      (MixedSmooth.finiteRepresentation (A := ArchimedeanMatrix F (r + 1)) σ π cm))
    (ψ : UnitaryAdditiveCharacter (Adeles F))
    (h : ∀ (i : Index F) (a : T.finiteInfiniteDecomposition.finite.toSubmodule)
      (x : ∀ l, T.placeDensityModels.subspace l),
      SliceRestrictionsProportional (T.placeTensorSlice i a x) j.toLinearMap
        (IsMixedWhittakerFunctional (r := r) ψ.complex σ π cm)) :
    HasArchimedeanWhittakerSliceComparison T σ π cm j ψ :=
  hasArchimedeanWhittakerSliceComparison_of_algebraicSlices T σ π cm j ψ h

section Completion

variable {F : Type u} [Field F] [NumberField F] [CompactSpace (AdeleQuotient F)] {r : ℕ}
  (T : CuspidalOperatorRealization F r) {b : T.realization.UnitaryForm}
  (B : OperatorUnitaryFormCore.AdelicCompletion b)

/-- The archimedean tensor condition for every standard character and compatible
mixed source map on the supplied adelic completion. -/
def CompletionArchimedeanWhittakerSlices : Prop :=
  let σ := finiteHilbertAction F (r + 1) B.action
  let π := infiniteHilbertAction F (r + 1) B.action
  let cm := hilbertCoordinateActions_commute F (r + 1) B.action
  ∀ (ψ : UnitaryAdditiveCharacter (Adeles F)), IsStandardAdditiveCharacter F ψ.complex →
    ∀ (j : T.realization.finiteRepresentation.IntertwiningMap
      (MixedSmooth.finiteRepresentation (A := ArchimedeanMatrix F (r + 1)) σ π cm)),
      (∀ w, (j w).val.val = b.toHilbert w) →
      HasArchimedeanWhittakerSliceComparison T σ π cm j ψ

set_option backward.isDefEq.respectTransparency true in
/-- The local Hilbert comparison supplies the archimedean slot condition
on the same completion. -/
theorem completionArchimedeanWhittakerSlices_of_comparisons
    (h : ∀ (i : Index F) (a : T.finiteInfiniteDecomposition.finite.toSubmodule)
      (x : ∀ j, T.placeDensityModels.subspace j),
        B.HasIndexedWhittakerSliceComparison (T.placeTensorSlice i a x)) :
    CompletionArchimedeanWhittakerSlices T B := by
  delta CompletionArchimedeanWhittakerSlices
  intro σ π cm ψ hψ j hj
  refine hasArchimedeanWhittakerSliceComparison_of_sliceRestrictions
    (F := F) (r := r) (E := b.HilbertCompletion) T σ π cm j ψ ?_
  intro i a x
  have hσ : σ = finiteHilbertAction F (r + 1) B.action := rfl
  have hπ : π = infiniteHilbertAction F (r + 1) B.action := rfl
  let slice := T.placeTensorSlice i a x
  have comparison := indexedSliceComparison_of_intertwiner (F := F) (r := r)
    (V := T.realization.Space) (ρ := T.realization.finiteRepresentation)
    (κ := T.realization.compactRepresentation) (b := b) (Z := T.placeDensityModels.subspace i)
    B slice (h i a x) σ π cm hσ hπ ψ hψ
  have proportional := comparison j
  apply proportional
  clear proportional comparison hπ hσ slice
  assumption

end Completion

/-- The actual band completion has the archimedean tensor slice condition,
given local unitary Whittaker uniqueness and the original mixed inclusion. -/
def CuspidalBandArchimedeanWhittakerSliceBridgeStatement : Prop :=
  UnitaryWhittakerMultiplicityOneStatement.{u} →
  ∀ (F : Type u) [Field F] [NumberField F] [CompactSpace (AdeleQuotient F)]
    (r : ℕ) (T : CuspidalOperatorRealization F r)
    (χ : IdeleClassGroup (𝓞 F) F →ₜ* ℂˣ) (hχ : ∀ z, ‖(χ z : ℂ)‖ = 1)
    (hTχ : T.realization.HasCentralCharacter χ) (b : T.realization.UnitaryForm)
    (hb : ComputesBandInnerProduct T.realization b),
    CompletionArchimedeanWhittakerSlices T (adelicCompletion T χ hχ hTχ b hb)

theorem cuspidalBandArchimedeanWhittakerSliceBridge :
    CuspidalBandArchimedeanWhittakerSliceBridgeStatement.{u} := by
  intro hUnique F _ _ _ r T χ hχ hTχ b hb
  exact completionArchimedeanWhittakerSlices_of_comparisons T _
    (CuspidalOperatorRealization.cuspidalMixedArchimedeanSliceComparison hUnique F r T χ hχ hTχ b hb)

end Langlands.Automorphic
