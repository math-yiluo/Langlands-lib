import Langlands.Geometry.LambdaAdicCoherentComparisonInputs

/-!
# The coherent realization data from the canonical pullback comparison

`coherentComparisonReduction` proves `CoherentComparisonReductionStatement`.
-/

universe u wX wY wR

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

namespace Langlands.Geometry.LambdaAdicRealization

open _root_.AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open _root_.AlgebraicGeometry.ProEtale.CondensedRing
open EtaleDerivedSections EtaleDerivedGlobalPullback EtaleFrobeniusCorrespondenceLefschetz
open EtaleInverseImage EtaleTorsorTrace Langlands.Shimura.Coefficients

-- The same small-hom localization as in `LambdaAdicComparison`.
noncomputable local instance (priority := 30000) coherentReductionDerived {X : Scheme.{u}}
    (R : Sheaf (Scheme.ProEt.topology X) Ab.{u + 1})
    [CategoryTheory.MonObj R] [CategoryTheory.IsCommMonObj R] :
    HasDerivedCategory.{u + 1}
      (CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology X) Ab.{u + 1}) R) :=
  HasDerivedCategory.ofIsGrothendieckAbelian.{u + 1, u + 1, u + 2} _

section Setting

variable {ℓ : ℕ} [Fact ℓ.Prime] {𝒪 K : Type u} [CommRing 𝒪] [IsLocalRing 𝒪]
  [Field K] [Algebra 𝒪 K] {P : CoefficientPresentation ℓ 𝒪 K}

variable {Ω : Type u} [Field Ω] [Fact (ringChar Ω).Prime] [Fact (ringChar Ω ≠ ℓ)]

/-- If the canonical comparison is an isomorphism on every lisse system, then so is the
canonical comparison of the realization functors. -/
theorem isIso_realizationPullbackMap {X Y : SeparatedFiniteType Ω} (f : Y.base ⟶ X.base)
    (hX : ∀ S : LisseSystems 𝒪 X.base.left, ProEtale.boundedConstructible
      (rationalRing ℓ X.base.left) ((ambientRealization P X.base.left).obj S.obj))
    (hY : ∀ S : LisseSystems 𝒪 Y.base.left, ProEtale.boundedConstructible
      (rationalRing ℓ Y.base.left) ((ambientRealization P Y.base.left).obj S.obj))
    (hL : ∀ S : LisseSystems 𝒪 X.base.left,
      IsLisseReductionSystem (S.obj ⋙ inverseImage f.left 𝒪))
    (h : ∀ S : LisseSystems 𝒪 X.base.left, IsIso ((ambientPullbackMap P f.left).app S.obj)) :
    IsIso (realizationPullbackMap f hX hY hL) := by
  have happ : ∀ S, IsIso ((realizationPullbackMap f hX hY hL).app S) := fun S ↦ by
    have : IsIso ((ObjectProperty.ι (ProEtale.boundedConstructible
        (rationalRing ℓ Y.base.left))).map ((realizationPullbackMap f hX hY hL).app S)) := h S
    exact isIso_of_reflects_iso _ (ObjectProperty.ι _)
  exact NatIso.isIso_of_isIso_app _

/-- `CoherentComparison` follows from the inputs about the canonical pullback comparison: the
realization data take the canonical comparisons as pullback isomorphisms. -/
theorem coherentComparison_of_canonical
    (hI : CanonicalPullbackIsIso P Ω) (hC : CanonicalPullbackCoherent P Ω)
    (hH : CanonicalCohomologyComparison.{u, wX, wY, wR} P Ω)
    (hS : CanonicalStalkComparison P Ω) :
    CoherentComparison.{u, wX, wY, wR} P Ω := by
  intro hL hU hB
  have iso : ∀ {X Y : SeparatedFiniteType Ω} (f : Y.base ⟶ X.base),
      IsIso (realizationPullbackMap f (hB X) (hB Y) (hL f.left)) := fun f ↦
    isIso_realizationPullbackMap f _ _ _ (hI hL hU hB f)
  let D : RealizationData P (Ω := Ω) :=
    { preservesLisse := hL
      finiteLevel := hU
      bounded := hB
      pullbackIso := fun f ↦ @asIso _ _ _ _ _ (iso f)
      pullbackId := (hC hL hU hB).1
      pullbackComp := (hC hL hU hB).2 }
  obtain ⟨c⟩ := hH D (fun _ ↦ rfl)
  obtain ⟨s⟩ := hS D (fun _ ↦ rfl)
  refine ⟨D, ⟨?_⟩⟩
  exact
    { cohomologyIso := c.cohomologyIso
      cohomologyPullback := c.cohomologyPullback
      cohomologyEndomorphism := c.cohomologyEndomorphism
      cohomologyTrace := c.cohomologyTrace
      stalkIso := s.stalkIso
      stalkPullback := s.stalkPullback }

end Setting

/-- **Reduction of the coherent comparison** to the inputs about the canonical pullback
comparison. -/
theorem coherentComparisonReduction : CoherentComparisonReductionStatement.{u, wX, wY, wR} := by
  intro hI hC hH hS k _ _ Ω _ _ _ 𝒪 _ _ _ _ _ _ K _ _ _ ℓ _ hℓ' hℓ P
  let _ : Fact (ringChar Ω).Prime := ⟨Algebra.ringChar_eq k Ω ▸ FiniteField.ringChar_prime k⟩
  let _ : Fact (ringChar Ω ≠ ℓ) := ⟨Algebra.ringChar_eq k Ω ▸ hℓ⟩
  exact coherentComparison_of_canonical (hI k Ω 𝒪 K ℓ hℓ' hℓ P) (hC k Ω 𝒪 K ℓ hℓ' hℓ P)
    (hH k Ω 𝒪 K ℓ hℓ' hℓ P) (hS k Ω 𝒪 K ℓ hℓ' hℓ P)

end Langlands.Geometry.LambdaAdicRealization
