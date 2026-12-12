import Langlands.AlgebraicGeometry.FiniteEtale.FieldGaloisSurjectivity
import Langlands.AlgebraicGeometry.FiniteEtale.SplitFieldCoverRefinement
import Langlands.Galois.Local.AbsoluteDefinitions
import Mathlib.FieldTheory.Galois.Infinite

/-! # The finite étale action of local inertia through its fixed field -/

noncomputable section

open CategoryTheory AlgebraicGeometry ValuativeRel IsLocalRing
open Langlands.AlgebraicGeometry.FiniteEtale

universe u

namespace Langlands.LocalGalois.SepClosed

section

variable (K Ω : Type u) [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] [Field Ω] [Algebra K Ω] [IsSepClosure K Ω]

/-- The maximal unramified subfield of the chosen separable closure, defined as the fixed
field of the kernel of the residual action. -/
def absoluteInertiaFixedField : IntermediateField K Ω :=
  IntermediateField.fixedField (absoluteInertia K Ω)

/-- The automorphisms fixing the maximal unramified subfield are the inertia subgroup. -/
theorem absoluteInertiaFixedField_fixingSubgroup :
    (absoluteInertiaFixedField K Ω).fixingSubgroup = absoluteInertia K Ω := by
  let : NontriviallyNormedField K := localNormedField K
  let : IsUltrametricDist K := localNormedField_ultrametric K
  let : CompleteSpace K := localNormedField_complete K
  let : Finite (ResidueField (baseIntegers K)) := localResidue_finite K
  exact InfiniteGalois.fixingSubgroup_fixedField ⟨absoluteInertia K Ω, inertia_isClosed K Ω⟩

local notation "L" => absoluteInertiaFixedField K Ω

section

variable {S : Scheme.{u}} (j : Spec (.of K) ⟶ S) {s : Spec (.of Ω) ⟶ S}
  (hs : Spec.algebraMap K Ω ≫ j = s) (fs : ∀ Y : Cover S, Finite (Fiber s Y))

/-- The inertia subgroup acts on the finite étale fibres at the geometric point induced by a
local field-valued point. -/
def inertiaFieldPointAction : absoluteInertia K Ω →* FundamentalGroup s fs :=
  (fieldPointGaloisActionAt j hs fs).comp (absoluteInertia K Ω).subtype

/-- The inertia action is continuous for the subgroup topology of the Krull group. -/
theorem continuous_inertiaFieldPointAction [IsAlgClosed Ω] :
    Continuous (inertiaFieldPointAction K Ω j hs fs) :=
  (continuous_fieldPointGaloisActionAt j hs fs).comp continuous_subtype_val

/-- The geometric point over the inertia fixed field maps to the original geometric point. -/
theorem absoluteInertiaFixedField_point_comp (h : Spec.algebraMap K Ω ≫ j = s) :
    Spec.algebraMap L Ω ≫ (Spec.algebraMap K L ≫ j) = s := by
  rw [← Category.assoc, fieldGeometricPoint_comp K L Ω, h]

end

end

/-- The image of inertia on the finite étale fibre functor is the image of the fundamental
group of the spectrum of the inertia fixed field under the pointed map. -/
def InertiaFieldPointRangeStatement : Prop :=
  ∀ (K Ω : Type u) [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] [Field Ω] [Algebra K Ω] [IsSepClosure K Ω] [IsAlgClosed Ω]
    (S : Scheme.{u}) (j : Spec (.of K) ⟶ S) (s : Spec (.of Ω) ⟶ S)
    (hs : Spec.algebraMap K Ω ≫ j = s) (fs : ∀ Y : Cover S, Finite (Fiber s Y))
    (ft : ∀ Y : Cover (Spec (.of (absoluteInertiaFixedField K Ω))),
      Finite (Fiber (Spec.algebraMap (absoluteInertiaFixedField K Ω) Ω) Y)),
    (inertiaFieldPointAction K Ω j hs fs).range =
      (fundamentalGroupMap (Spec.algebraMap K (absoluteInertiaFixedField K Ω) ≫ j)
        (Spec.algebraMap (absoluteInertiaFixedField K Ω) Ω) s
        (absoluteInertiaFixedField_point_comp K Ω j hs) ft fs).range

/-- The Galois group over the inertia fixed field is inertia, and its action on the fibre
functor over that field is surjective. -/
theorem inertiaFieldPointRange : InertiaFieldPointRangeStatement.{u} := by
  intro K Ω _ _ _ _ _ _ _ _ S j s hs fs ft
  let E := absoluteInertiaFixedField K Ω
  let t := Spec.algebraMap E Ω
  let b := Spec.algebraMap K E ≫ j
  have h := absoluteInertiaFixedField_point_comp K Ω j hs
  let φ := fundamentalGroupMap b t s h ft fs
  let ψ := fieldPointGaloisActionAt (𝟙 _) (Category.comp_id t) ft
  let e : absoluteInertia K Ω ≃* Gal(Ω/E) :=
    (MulEquiv.subgroupCongr (absoluteInertiaFixedField_fixingSubgroup K Ω).symm).trans
      (absoluteInertiaFixedField K Ω).fixingSubgroupEquiv
  have he (σ : absoluteInertia K Ω) : (e σ).restrictScalars K = σ.1 := by
    ext x
    rfl
  have hcomp (σ : absoluteInertia K Ω) :
      φ (ψ (e σ)) = inertiaFieldPointAction K Ω j hs fs σ := by
    exact (fundamentalGroupMap_fieldPointGaloisActionAt b j (𝟙 _) hs
      (Category.comp_id t) h fs ft (e σ)).trans
        (congrArg (fieldPointGaloisActionAt j hs fs) (he σ))
  have hsurj : Function.Surjective ψ := fieldGaloisSurjectivity E Ω
  change (inertiaFieldPointAction K Ω j hs fs).range = φ.range
  apply Subgroup.ext
  intro γ
  constructor
  · rintro ⟨σ, rfl⟩
    exact ⟨ψ (e σ), hcomp σ⟩
  · rintro ⟨g, rfl⟩
    obtain ⟨σ, rfl⟩ := hsurj g
    refine ⟨e.symm σ, ?_⟩
    rw [← hcomp, e.apply_symm_apply]

end Langlands.LocalGalois.SepClosed
