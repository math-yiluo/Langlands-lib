import Langlands.Stabilization.Geometric.LocalProduct
import Langlands.GroupScheme.Rational.ParabolicWhiteheadIsomorphism
import Langlands.Global.CanonicalIntegralModelCompletions
import Langlands.GroupScheme.IntegralModel.SemilinearExtension
import Langlands.GroupScheme.IntegralModel.ArithmeticReductiveSpreading
import Langlands.GroupScheme.Reductive.GenericSpreadingProof
import Langlands.GroupScheme.Reductive.BaseChange

/-! # Adelic images and arithmetic models for component localizations -/

noncomputable section

open CategoryTheory AlgebraicGeometry Filter
open scoped CategoryTheory.MonObj ValuativeRel
open Langlands.Global Langlands.GroupScheme
open Langlands.Global.IntegralModelCompletions Langlands.GroupScheme.GaloisPointComparison

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000

universe u

namespace Langlands.Stabilization.Geometric

variable {F : Type u} [Field F] [NumberField F]

/-- A fixed closed representation of a component gives a subgroup at each finite place. -/
def Component.coefficientLevel (C : Component F) (v : FinitePlace F) :
    Subgroup (FinitePlaceGroupPoints F C.G v) :=
  letI := C.reductive.isAffineHom
  letI := C.reductive.smooth
  FiniteTypeIntegralFamily.subgroup F C.G v

namespace ComponentLocalization

variable {C : Component F}

/-- Identify the original coefficient points with points of the local component. -/
def fromPlaceEquiv {v : Place F} {D : Component (AtPlace F v)} (b : ComponentLocalization C D) :
    PlaceGroupPoints F C.G v ≃* D.points := by
  cases v with
  | inl w =>
    exact (baseChangeCoeffEquiv F w.Completion C.G).symm.trans (rationalPoints.mapEquiv b.iso)
  | inr v =>
    exact (baseChangeCoeffEquiv F (FiniteCompletion F v) C.G).symm.trans
      (rationalPoints.mapEquiv b.iso)

theorem fromPlaceEquiv_atPlace {v : Place F} {D : Component (AtPlace F v)}
    (b : ComponentLocalization C D) (y : AdelicGroupPoints F C.G) :
    b.fromPlaceEquiv (AdelicGroupPoints.atPlace F C.G v y) = b.atPlace y := by
  cases v <;> rfl

/-- The image of the fixed integral subgroup under a component localization. -/
def level {v : FinitePlace F} {D : Component (AtPlace F (.inr v))}
    (b : ComponentLocalization C D) : Subgroup D.points :=
  (C.coefficientLevel v).map b.fromPlaceEquiv.toMonoidHom

/-- The actual image of adelic points is cut out by these subgroups. -/
theorem restricted_level {D : ∀ v : Place F, Component (AtPlace F v)}
    (b : ∀ v, ComponentLocalization C (D v)) (x : ∀ v, (D v).points) :
    (∃ y : AdelicGroupPoints F C.G, ∀ v, (b v).atPlace y = x v) ↔
      ∀ᶠ v : FinitePlace F in cofinite, x (.inr v) ∈ (b (.inr v)).level := by
  let := C.reductive.isAffineHom
  let := C.reductive.smooth
  let := isAffine_of_isAffineHom C.G.X.hom
  constructor
  · rintro ⟨y, hy⟩
    filter_upwards [FiniteTypeIntegralFamily.eventually_projection_mem F C.G
      (AdelicGroupPoints.finite F C.G y)] with v hv
    rw [← AdelicGroupPoints.atFinitePlace_eq_finite] at hv
    exact ⟨_, hv, ((b (.inr v)).fromPlaceEquiv_atPlace y).trans (hy (.inr v))⟩
  · intro hx
    let z := fun v => (b v).fromPlaceEquiv.symm (x v)
    have hz : AdelicGroupPoints.IsAdelicFamily F C.G z := by
      intro a
      filter_upwards [hx, FiniteTypeIntegralFamily.eventually_uniform_integral F C.G a]
        with v hv ha
      exact ha _ (Subgroup.mem_map_equiv.mp hv)
    refine ⟨AdelicGroupPoints.glue F C.G z hz, fun v => ?_⟩
    rw [← fromPlaceEquiv_atPlace, AdelicGroupPoints.atPlace_glue]
    exact MulEquiv.apply_symm_apply _ _

section Models

variable {S : Finset (FinitePlace F)}
    (M : IntegralModel ((S : Set (FinitePlace F)).integer F) F C.G)

private theorem map_canonicalSubgroup {v : FinitePlace F} (hv : v ∉ S)
    {D : Component (AtPlace F (.inr v))} (b : ComponentLocalization C D) :
    (canonicalSubgroup F S ⟨v, hv⟩ M).map b.fromPlaceEquiv.toMonoidHom =
      (canonicalModel F S ⟨v, hv⟩ M).integralPoints.map (rationalPoints.map b.iso.hom) := by
  let N := canonicalModel F S ⟨v, hv⟩ M
  let e := baseChangeCoeffEquiv F (FiniteCompletion F v) C.G
  change (N.coefficientIntegralPoints F (FiniteCompletion F v)).map _ = _
  rw [IntegralModel.coefficientIntegralPoints_eq_map, Subgroup.map_map]
  apply congrArg N.integralPoints.map
  apply MonoidHom.ext
  intro y
  change rationalPoints.map b.iso.hom (e.symm (e y)) = rationalPoints.map b.iso.hom y
  rw [MulEquiv.symm_apply_apply]

/-- The finite-place subgroup can be computed with any fixed arithmetic model,
with an exceptional set independent of the local identifications. -/
theorem eventually_level_eq_map :
    ∀ᶠ v : FinitePlace F in cofinite, ∀ hv : v ∉ S,
      ∀ {D : Component (AtPlace F (.inr v))} (b : ComponentLocalization C D),
        b.level = (canonicalModel F S ⟨v, hv⟩ M).integralPoints.map
          (rationalPoints.map b.iso.hom) := by
  let := C.reductive.isAffineHom
  let := C.reductive.smooth
  filter_upwards [eventually_subgroup_eq F S M] with v hv h D b
  have he : C.coefficientLevel v = canonicalSubgroup F S ⟨v, h⟩ M :=
    (hv h).trans (canonicalSubgroup_eq_subgroup F S ⟨v, h⟩ M).symm
  rw [level, he]
  exact map_canonicalSubgroup (C := C) M h b

end Models

/-- Almost everywhere the actual transported subgroup is the image of a reductive
model over the canonical valuation integers. -/
theorem eventually_reductive_level (C : Component F) :
    ∀ᶠ v : FinitePlace F in cofinite,
      ∀ {D : Component (AtPlace F (.inr v))} (b : ComponentLocalization C D),
        letI := FiniteCompletion.valuativeRel v
        ∃ M : IntegralModel ↥𝒪[FiniteCompletion F v] (FiniteCompletion F v) D.G,
          IsReductive M.group ∧ M.integralPoints = b.level := by
  let A := IntegralModel.ArithmeticSpreading.reductiveModelData F
    genericReductivitySpreading C.G C.reductive
  have hS : ∀ᶠ v in cofinite, v ∉ A.places := A.places.finite_toSet.compl_mem_cofinite
  filter_upwards [hS, eventually_level_eq_map (C := C) A.model] with v hv he D b
  let := FiniteCompletion.valuativeRel v
  let M := canonicalModel F A.places ⟨v, hv⟩ A.model
  refine ⟨M.retarget b.iso, ?_, (M.retarget_integralPoints b.iso).trans (he hv b).symm⟩
  exact A.reductive.baseChange (Spec.map (CommRingCat.ofHom
    (canonicalIntegerMap F A.places ⟨v, hv⟩)))

end ComponentLocalization

end Langlands.Stabilization.Geometric
