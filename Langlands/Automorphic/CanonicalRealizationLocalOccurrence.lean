import Langlands.Automorphic.CanonicalRealizationCompletion
import Langlands.Automorphic.AssociatedPresentationComparison
import Langlands.Representation.CompactCoefficient.GroupTransport
import Langlands.Representation.Hecke.CornerGroupTransport
import Langlands.Representation.Smooth.FixedVectors.LawsProof
import Langlands.Representation.Smooth.SmoothPart.FixedVectorsDefinitions
import Langlands.TraceFormula.GeneralLinearCuspidalLocalComponentTraceStatement

/-! # Finite local occurrences in the canonical quotient realization -/

noncomputable section

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 2600

open CategoryTheory AlgebraicGeometry MeasureTheory NumberField
open scoped CategoryTheory.MonObj

namespace Langlands.Automorphic.DiscreteHeckeIsolation

open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.Global.RestrictionSplitCentre
open Langlands.GroupScheme Langlands.TraceFormula OperatorDeterminantSlice

local instance canonicalOccurrenceAffine (F : Type) [Field F] (n : ℕ) :
    IsAffine (GroupScheme.GeneralLinear.groupScheme (Fin n) (CommRingCat.of F)).X.left :=
  GroupScheme.GeneralLinear.isAffine_groupScheme (Fin n) (CommRingCat.of F)

local instance canonicalOccurrenceSmooth (F : Type) [Field F] (n : ℕ) :
    Smooth (GroupScheme.GeneralLinear.groupScheme (Fin n) (CommRingCat.of F)).X.hom :=
  GroupScheme.GeneralLinear.smoothStatement (Fin n) (CommRingCat.of F)

local instance canonicalOccurrenceRationalGroup (F : Type) [Field F] [NumberField F] (n : ℕ) :
    AddCommGroup (RationalInvariantFunctions F n) := Submodule.addCommGroup _
local instance canonicalOccurrenceContinuousGroup (F : Type) [Field F] [NumberField F] (n : ℕ) :
    AddCommGroup (ContinuousRationalFunctions F n) := Submodule.addCommGroup _
local instance canonicalOccurrenceFiniteSmoothGroup (F : Type) [Field F] [NumberField F] (n : ℕ) :
    AddCommGroup (FiniteSmoothRationalFunctions F n) := Submodule.addCommGroup _
local instance canonicalOccurrenceFormsGroup (F : Type) [Field F] [NumberField F] (n : ℕ) :
    AddCommGroup (AutomorphicForms F n) := Submodule.addCommGroup _
local instance canonicalOccurrenceStableGroup (F : Type) [Field F] [NumberField F] (n : ℕ) :
    AddCommGroup (StableAutomorphicFunctions F n) := Submodule.addCommGroup _
local instance canonicalOccurrenceRealizationGroup {F : Type} [Field F] [NumberField F] {n : ℕ}
    (R : OperatorRealization F n) : AddCommGroup R.Space := Submodule.addCommGroup _
local instance canonicalOccurrenceLocalGroup {F : Type} [Field F] [NumberField F] {n : ℕ}
    {p : Langlands.Global.FinitePlace F} (C : LocalRealization F n p) :
    AddCommGroup C.Space := Submodule.addCommGroup _

variable (F : Type) [Field F] [NumberField F] [CompactSpace (AdeleQuotient F)] (r : ℕ)

local notation "GLG" => GroupScheme.GeneralLinear.groupScheme (Fin (r + 1)) (CommRingCat.of F)
local notation "hGL" => isConnectedReductive_generalLinear F (Fin (r + 1))
local notation "L" => Lp ℂ 2 (canonicalMeasure F GLG)
local notation "π" => canonicalL2RightAction F GLG centralSplitTorusCharacter hGL

variable (p : Langlands.Global.FinitePlace F)

local notation "eₚ" => localGLHomeomorph F (r + 1) (Sum.inr p)
local notation "Gₚ" => PlaceGroupPoints F GLG (Sum.inr p)
local notation "πₚ" =>
  (MonoidHom.comp (π) (ofPlace F GLG (Sum.inr p)) : Representation ℂ Gₚ L)

omit [CompactSpace (AdeleQuotient F)] in
set_option maxHeartbeats 120000 in
private theorem canonicalL2LocalAction_localGLHomeomorph
    (g : PlaceGroupPoints F GLG (.inr p)) (x : L) :
    canonicalL2LocalAction F r p (eₚ g) x = πₚ g x := by
  change πₚ ((eₚ).symm (eₚ g)) x = πₚ g x
  rw [ContinuousMulEquiv.symm_apply_apply]

variable {R : CuspidalOperatorRealization F r}

set_option maxHeartbeats 220000 in
/-- The canonical form-class map intertwines the realization with the canonical Hilbert
space after restriction to the actual points at a finite place. -/
theorem exists_canonicalRealizationLocalIntertwiner
    {χ : IdeleClassGroup (𝓞 F) F →ₜ* ℂˣ}
    {hχ : ∀ z, ‖(χ z : ℂ)‖ = 1} {hRχ : R.realization.HasCentralCharacter χ}
    {b : R.realization.UnitaryForm} {hb : ComputesBandInnerProduct R.realization b}
    (hcomp : HasCanonicalRealizationCompletion F r R χ hχ hRχ b hb) :
    ∃ j : Representation.IntertwiningMap
        ((R.realization.localRepresentation p).comp (eₚ).toMonoidHom) πₚ,
      Function.Injective j ∧ LinearMap.range j.toLinearMap ≤ cuspidalRealizationClosure F r R := by
  obtain ⟨φ, hφ, hclosure, hloc, _⟩ := hcomp
  let j : Representation.IntertwiningMap
      ((R.realization.localRepresentation p).comp (eₚ).toMonoidHom) πₚ :=
    { toLinearMap := φ
      isIntertwining' := fun g => LinearMap.ext fun x =>
        (hloc p (eₚ g) x).trans (canonicalL2LocalAction_localGLHomeomorph F r p g (φ x)) }
  exact ⟨j, hφ, hclosure ▸ Submodule.le_topologicalClosure _⟩

set_option maxHeartbeats 260000 in
/-- The presented local component embeds in the closure of the cuspidal form classes.
The intertwiner acts on the actual local points through their matrix chart. -/
theorem exists_canonicalPresentedLocalIntertwiner
    {χ : IdeleClassGroup (𝓞 F) F →ₜ* ℂˣ}
    {hχ : ∀ z, ‖(χ z : ℂ)‖ = 1} {hRχ : R.realization.HasCentralCharacter χ}
    {b : R.realization.UnitaryForm} {hb : ComputesBandInnerProduct R.realization b}
    (hcomp : HasCanonicalRealizationCompletion F r R χ hχ hRχ b hb)
    (P : CuspidalSpectralPresentation.{0, 0} R) :
    ∃ j : (localRealizationPlaceRepresentation (P.localComponent p)).IntertwiningMap πₚ,
      Function.Injective j ∧ LinearMap.range j.toLinearMap ≤ cuspidalRealizationClosure F r R := by
  obtain ⟨j, hj, hjrange⟩ := exists_canonicalRealizationLocalIntertwiner F r p hcomp
  let a := R.realization.localSubspaceInclusion p (P.localComponent p) (P.localComponent_le_full p)
  let aₚ : (localRealizationPlaceRepresentation (P.localComponent p)).IntertwiningMap
      ((R.realization.localRepresentation p).comp (eₚ).toMonoidHom :
        Representation ℂ Gₚ R.realization.Space) :=
    { toLinearMap := a.toLinearMap
      isIntertwining' := fun g => a.isIntertwining' (eₚ g) }
  have ha : Function.Injective aₚ :=
    R.realization.localSubspaceInclusion_injective p (P.localComponent p) (P.localComponent_le_full p)
  refine ⟨j.comp aₚ, hj.comp ha, ?_⟩
  rintro x ⟨y, rfl⟩
  exact hjrange ⟨aₚ y, rfl⟩

set_option maxHeartbeats 450000 in
/-- Local isotypy of the canonical closure identifies its finite local factor with the
component of the cuspidal presentation. -/
theorem canonicalPresentedLocalEquivOfIsotypy
    {χ : IdeleClassGroup (𝓞 F) F →ₜ* ℂˣ}
    {hχ : ∀ z, ‖(χ z : ℂ)‖ = 1} {hRχ : R.realization.HasCentralCharacter χ}
    {b : R.realization.UnitaryForm} {hb : ComputesBandInnerProduct R.realization b}
    (hcomp : HasCanonicalRealizationCompletion F r R χ hχ hRχ b hb)
    (P : CuspidalSpectralPresentation.{0, 0} R) (hI : (P.localComponent p).IsIrreducible)
    {V : Type} [AddCommGroup V] [Module ℂ V] (σ : Representation ℂ Gₚ V)
    (hIso : ∀ (W : Type) [AddCommGroup W] [Module ℂ W] (τ : Representation ℂ Gₚ W),
      IsSmooth τ → τ.IsIrreducible → ∀ j : W →ₗ[ℂ] L, j ≠ 0 →
        LinearMap.range j ≤ cuspidalRealizationClosure F r R →
        (∀ y x, j (τ y x) = πₚ y (j x)) →
        ∃ E : W ≃ₗ[ℂ] V, ∀ y x, E (τ y x) = σ y (E x)) :
    Nonempty ((localRealizationPlaceRepresentation (P.localComponent p)).Equiv σ) := by
  let A := P.localComponent p
  let τ := localRealizationPlaceRepresentation A
  have hτs : IsSmooth τ := isSmooth_comp (eₚ).toMonoidHom (eₚ).continuous A.isSmooth
  have hτI : τ.IsIrreducible :=
    (isIrreducible_comp_continuousMulEquiv_iff A.representation eₚ).2 hI
  obtain ⟨j, hj, hjP⟩ := exists_canonicalPresentedLocalIntertwiner F r p hcomp P
  let := hτI
  have : Nontrivial τ.asModule := IsSimpleModule.nontrivial (MonoidAlgebra ℂ Gₚ) τ.asModule
  have : Nontrivial A.Space := τ.asModuleEquiv.symm.toEquiv.nontrivial
  obtain ⟨x, hx⟩ := exists_ne (0 : A.Space)
  have hj₀ : j.toLinearMap ≠ 0 := fun he => hx (hj (by simp only [← j.toLinearMap_apply, he,
    LinearMap.zero_apply]))
  obtain ⟨E, hE⟩ := hIso A.Space τ hτs hτI j.toLinearMap hj₀ hjP j.isIntertwining
  exact ⟨Representation.Equiv.mk E (fun y => LinearMap.ext (hE y))⟩

set_option maxHeartbeats 450000 in
/-- The canonical closure's local corner character pulls back to the realization when the
presented local factor has a nonzero vector fixed by the level subgroup. -/
theorem hasCanonicalRealizationCornerCharacter
    {χ : IdeleClassGroup (𝓞 F) F →ₜ* ℂˣ}
    {hχ : ∀ z, ‖(χ z : ℂ)‖ = 1} {hRχ : R.realization.HasCentralCharacter χ}
    {b : R.realization.UnitaryForm} {hb : ComputesBandInnerProduct R.realization b}
    (hcomp : HasCanonicalRealizationCompletion F r R χ hχ hRχ b hb)
    (P : CuspidalSpectralPresentation.{0, 0} R)
    (haar : Measure Gₚ) [haar.IsHaarMeasure] (K : OpenSubgroup Gₚ) (hK : IsCompact (K : Set Gₚ))
    (char : Hecke.HeckeAlgebra.Corner haar K hK →ₐ[ℂ] ℂ)
    (hchar : Hecke.HasCornerCharacterOn haar K hK πₚ (cuspidalRealizationClosure F r R) char)
    (hfix : ∃ x : fixedVectors (localRealizationPlaceRepresentation (P.localComponent p))
      K.toSubgroup, x ≠ 0) :
    Hecke.HasCornerCharacterOn haar K hK
      ((R.realization.localRepresentation p).comp (eₚ).toMonoidHom) ⊤ char := by
  obtain ⟨j, hj, hjr⟩ := exists_canonicalRealizationLocalIntertwiner F r p hcomp
  let a := R.realization.localSubspaceInclusion p (P.localComponent p) (P.localComponent_le_full p)
  let aₚ : Representation.IntertwiningMap
      (localRealizationPlaceRepresentation (P.localComponent p))
      ((R.realization.localRepresentation p).comp (eₚ).toMonoidHom) :=
    { toLinearMap := a.toLinearMap
      isIntertwining' := fun g => a.isIntertwining' (eₚ g) }
  have ha : Function.Injective aₚ :=
    R.realization.localSubspaceInclusion_injective p (P.localComponent p) (P.localComponent_le_full p)
  obtain ⟨x, hx⟩ := hfix
  let aK := fixedVectorsMap aₚ K.toSubgroup
  have haK : Function.Injective aK := fixedVectorsMap_injective aₚ ha K.toSubgroup
  have hy : aK x ≠ 0 := fun he => hx (haK (he.trans aK.map_zero.symm))
  let E := smoothPartFixedVectorsEquiv
    ((R.realization.localRepresentation p).comp (eₚ).toMonoidHom) K
  exact hchar.of_injective j hj hjr ⟨E.symm (aK x), E.symm.map_ne_zero_iff.mpr hy⟩

end Langlands.Automorphic.DiscreteHeckeIsolation
