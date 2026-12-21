import Langlands.Stabilization.Geometric.Descent.SL2Pair.Frame
import Langlands.Stabilization.Geometric.Descent.SL2Pair.Levels
import Langlands.Stabilization.Geometric.Descent.GlobalLocalization
import Langlands.GroupScheme.IntegralModel.LocalCompactPoints
import Langlands.GroupScheme.IntegralModel.AdicCongruenceTopology

/-! # Adelic and local points of the one-component product -/

noncomputable section

universe u

open CategoryTheory _root_.AlgebraicGeometry
open scoped CategoryTheory.MonObj ValuativeRel
open Langlands.GroupScheme Langlands.GroupScheme.GaloisPointComparison
open Langlands.Global Langlands.Global.AdelicGroupPoints

namespace Langlands.Stabilization.Geometric.Descent.SL2Pair

section Comparison

variable (F L R : Type u) [Field F] [Field L] [Algebra F L]
  [CommRing R] [IsDomain R] [Algebra R L] [IsFractionRing R L]

/-- A model for the group over the local field itself. -/
def localModel : IntegralModel R L (group L) := by
  let := (group_reductive R).smooth
  exact {
    group := group R
    affine := (group_reductive R).isAffineHom
    genericIso := changeIso R L }

/-- The generic comparison on points, removing the original field of definition. -/
def coeffComparison :
    (group F).affinePoints (CommAlgCat.of F L) ≃* rationalPoints (group L) :=
  (baseChangeCoeffEquiv F L (group F)).symm.trans
    (isoPointsEquiv (changeIso F L) (Over.mk (𝟙 _)))

theorem coeffComparison_integral (s : rationalPoints (group R)) :
    coeffComparison F L ((integralModel F L R).coefficientPointMap F L s) =
      changeSection R L s := by
  change isoPointsEquiv (changeIso F L) _ ((baseChangeCoeffEquiv F L (group F)).symm
    (baseChangeCoeffEquiv F L (group F) ((integralModel F L R).integralPointMap s))) = _
  rw [MulEquiv.symm_apply_apply, isoPointsEquiv_apply]
  change (baseChangeSectionHom (Spec.algebraMap R L) (group R) s ≫
      ((changeIso R L).hom.hom.hom ≫ (changeIso F L).inv.hom.hom)) ≫
      (changeIso F L).hom.hom.hom = _
  simp only [Category.assoc, ← Grp.comp_hom_hom, Iso.inv_hom_id, Category.comp_id]
  rfl

theorem coeffComparison_mem (x : (group F).affinePoints (CommAlgCat.of F L)) :
    coeffComparison F L x ∈ (localModel L R).integralPoints ↔ x ∈ level F L R := by
  constructor
  · rintro ⟨s, hs⟩
    exact ⟨s, (coeffComparison F L).injective ((coeffComparison_integral F L R s).trans hs)⟩
  · rintro ⟨s, rfl⟩
    exact ⟨s, (coeffComparison_integral F L R s).symm⟩

end Comparison

variable (F : Type u) [Field F] [NumberField F]

attribute [local instance] completionValuativeRel completionLocalField

abbrev localComponent (v : Place F) := component (AtPlace F v)

def localLevel (v : FinitePlace F) : Subgroup (localComponent F (.inr v)).points :=
  (localModel (FiniteCompletion F v) 𝒪[FiniteCompletion F v]).integralPoints

theorem localLevel_compactOpen (v : FinitePlace F) :
    letI := (localComponent F (.inr v)).pointTopology
    IsCompact (localLevel F v : Set (localComponent F (.inr v)).points) ∧
      IsOpen (localLevel F v : Set (localComponent F (.inr v)).points) := by
  let M := localModel (FiniteCompletion F v) 𝒪[FiniteCompletion F v]
  let := (group_reductive (FiniteCompletion F v)).isAffineHom
  let := isAffine_of_isAffineHom (group (FiniteCompletion F v)).X.hom
  refine ⟨M.isCompact_integralPoints_localField, M.isOpen_integralPoints_of_isOpen_range ?_⟩
  change IsOpen (Set.range ((↑) : 𝒪[FiniteCompletion F v] → FiniteCompletion F v))
  rw [Subtype.range_coe, FiniteCompletion.canonicalIntegers_eq]
  exact Valued.isOpen_valuationSubring (FiniteCompletion F v)

def placeComparison : ∀ v : Place F, PlaceGroupPoints F (group F) v ≃* (localComponent F v).points
  | .inl w => coeffComparison F w.Completion
  | .inr v => coeffComparison F (FiniteCompletion F v)

theorem placeComparison_mem (v : FinitePlace F) (x : PlaceGroupPoints F (group F) (.inr v)) :
    placeComparison F (.inr v) x ∈ localLevel F v ↔ x ∈ splitLevels F (.inr v) :=
  coeffComparison_mem F (FiniteCompletion F v) 𝒪[FiniteCompletion F v] x

theorem placeComparison_atPlace (v : Place F) (x : AdelicGroupPoints F (group F)) :
    placeComparison F v (atPlace F (group F) v x) =
      (componentLocalization F (AtPlace F v)).atPlace (v := v) x := by
  cases v <;> rfl

/-- Existence of a single adelic point in terms of the split integral subgroups. -/
def RestrictedProductStatement : Prop :=
  ∀ (k : Type u) [Field k] [NumberField k] (x : ∀ v, PlaceGroupPoints k (group k) v),
    (∃ y : AdelicGroupPoints k (group k), ∀ v, atPlace k (group k) v y = x v) ↔
      ∀ᶠ v : FinitePlace k in Filter.cofinite, x (.inr v) ∈ splitLevels k (.inr v)

theorem localLevel_restricted (h : RestrictedProductStatement.{u})
    (x : ∀ v, (localComponent F v).points) :
    (∃ y : AdelicGroupPoints F (group F),
      ∀ v, (componentLocalization F (AtPlace F v)).atPlace (v := v) y = x v) ↔
      ∀ᶠ v : FinitePlace F in Filter.cofinite, x (.inr v) ∈ localLevel F v := by
  have he := h F (fun v => (placeComparison F v).symm (x v))
  simp only [← placeComparison_atPlace]
  simpa only [MulEquiv.eq_symm_apply, ← placeComparison_mem, MulEquiv.apply_symm_apply] using he

/-- The global one-component product with its actual finite integral levels. -/
def globalGroup (h : Hilbert90Statement.{u}) (hr : RestrictedProductStatement.{u}) :
    GlobalKGroup F :=
  SingleComponent.global (C := component F) (D := localComponent F)
    (component_trivialImage F h) (fun v => component_trivialImage (AtPlace F v) h)
    (fun v => ClosureMap.ofAlgebra F (AtPlace F v))
    (fun v => componentLocalization F (AtPlace F v)) (localLevel F)
    (localLevel_compactOpen F) (localLevel_restricted F hr)

end Langlands.Stabilization.Geometric.Descent.SL2Pair
