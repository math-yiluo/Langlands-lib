import Langlands.Endoscopy.EllipticSL2.RealProductQuadraticHecke
import Langlands.Stabilization.Elliptic.SL2.Determinant
import Nyll.ClassFieldTheory.AlgebraicNumberTheory.Idele.Norm
import Nyll.ClassFieldTheory.GlobalClassFieldTheory.Reciprocity.OnePlaceNormKernel

/-! # One-place components of the idelic determinant labels for elliptic SL₂ -/

noncomputable section
open Langlands.Global Langlands.ClassFieldTheory.Global
open GlobalClassFieldTheory.Reciprocity
open scoped QuadraticAlgebra

namespace Langlands.Endoscopy.EllipticSL2.RealSheets.ProductRows.Arithmetic.Determinant
set_option autoImplicit false
attribute [local instance] quadraticNumberField
open Langlands.Stabilization.Elliptic.SL2 (IdeleLabels)
local notation "sgn" => Langlands.Stabilization.Elliptic.SL2.sign

variable {K : Type} [Field K] [NumberField K] (d : K) [Fact (¬ IsSquare d)]

local instance : IsAbelianGalois K (Extension d) where
  is_comm := ⟨fun x y => (IsCyclic.commGroup (α := Extension d ≃ₐ[K] Extension d)).mul_comm x y⟩

/-- Determinant classes before dividing out principal idèles. -/
def label : IdeleGroup K →* IdeleLabels d :=
  QuotientGroup.mk' (IdeleGroup.norm K (Extension d)).range

theorem label_surjective : Function.Surjective (label d) := QuotientGroup.mk'_surjective _

theorem label_eq_one (x : IdeleGroup K) :
    label d x = 1 ↔ x ∈ ideleNormSubgroup (K := K) (L := Extension d) := by
  rw [label, QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff]
  constructor
  · rintro ⟨y, rfl⟩
    exact ⟨(relativeIdeleBaseChangeMulEquiv (K := K) (L := Extension d)).symm y, rfl⟩
  · rintro ⟨y, rfl⟩
    exact ⟨relativeIdeleBaseChangeMulEquiv (K := K) (L := Extension d) y,
      IdeleGroup.norm_relativeIdeleBaseChangeMulEquiv _ _ _⟩

theorem sign_label (x : IdeleGroup K) :
    sgn d (label d x) = quadraticIdeleNormSign K (Extension d) x := rfl

theorem sign_cases (q : IdeleLabels d) : sgn d q = 1 ∨ sgn d q = -1 := by
  classical
  obtain ⟨x, rfl⟩ := label_surjective d q
  let a : ℂ := if quadraticIdeleNormObstruction K (Extension d) x = 1 then 1 else -1
  change a = 1 ∨ a = -1
  unfold a
  split <;> simp

private theorem sign_label_one (x : IdeleGroup K) :
    sgn d (label d x) = 1 ↔ quadraticIdeleNormObstruction K (Extension d) x = 1 := by
  classical
  change (if quadraticIdeleNormObstruction K (Extension d) x = 1 then (1 : ℂ) else -1) = 1 ↔ _
  split <;> simp_all
  norm_num

def infiniteLabel (v : InfinitePlace K) : v.Completionˣ →* IdeleLabels d :=
  (label d).comp (IdeleGroup.infinitePlaceIdele v)

def finiteLabel (v : FinitePlace K) : (FiniteCompletion K v)ˣ →* IdeleLabels d :=
  (label d).comp (IdeleGroup.finitePlaceIdele v)

theorem infiniteLabel_one (v : InfinitePlace K) (x : v.Completionˣ) :
    infiniteLabel d v x = 1 ↔
      x ∈ infiniteTensorNormSubgroup (K := K) (L := Extension d) v := by
  rw [infiniteLabel, MonoidHom.comp_apply, label_eq_one, infinitePlaceIdele_mem_ideleNormSubgroup_iff]

theorem finiteLabel_one (v : FinitePlace K) (x : (FiniteCompletion K v)ˣ) :
    finiteLabel d v x = 1 ↔ x ∈ (localTensorNorm (K := K) (L := Extension d) v).range := by
  rw [finiteLabel, MonoidHom.comp_apply, label_eq_one, finitePlaceIdele_mem_ideleNormSubgroup_iff]

theorem sign_infiniteLabel_one (v : InfinitePlace K) (x : v.Completionˣ) :
    sgn d (infiniteLabel d v x) = 1 ↔ infiniteLabel d v x = 1 := by
  rw [infiniteLabel_one, infiniteLabel, MonoidHom.comp_apply, sign_label_one]
  change arithmeticGlobalNormResidueMonoidHom K (Extension d)
    (IdeleGroup.infinitePlaceIdeleClass v x) = 1 ↔ _
  rw [← MonoidHom.mem_ker, arithmeticGlobalNormResidueMonoidHom_ker,
    infinitePlaceIdeleClass_mem_ideleClassNorm_range_iff]

theorem sign_finiteLabel_one (v : FinitePlace K) (x : (FiniteCompletion K v)ˣ) :
    sgn d (finiteLabel d v x) = 1 ↔ finiteLabel d v x = 1 := by
  rw [finiteLabel, MonoidHom.comp_apply, sign_label_one, label_eq_one,
    finitePlaceIdele_mem_ideleNormSubgroup_iff_chosenLocalNorm,
    ← chosenFinitePlaceArtinMonoidHom_eq_one_iff_chosenLocalNorm,
    ← globalNormResidueMonoidHom_comp_finitePlaceIdeleClass]
  change arithmeticGlobalNormResidueMonoidHom K (Extension d)
    (IdeleGroup.finitePlaceIdeleClass v x) = 1 ↔ _
  rw [arithmeticGlobalNormResidueMonoidHom_apply, inv_eq_one]
  rfl

/-- Retain the component at one infinite place and set every other component to one. -/
def infinitePart (v : InfinitePlace K) : IdeleLabels d →* IdeleLabels d :=
  QuotientGroup.lift _ ((infiniteLabel d v).comp (IdeleGroup.infiniteComponent v)) (by
    intro x hx
    apply (infiniteLabel_one d v _).mpr
    exact infiniteComponent_mem_infiniteTensorNormSubgroup_of_mem_relativeNorm_range x
      ((label_eq_one d x).mp ((QuotientGroup.eq_one_iff _).mpr hx)) v)

/-- Retain the component at one finite place and set every other component to one. -/
def finitePart (v : FinitePlace K) : IdeleLabels d →* IdeleLabels d :=
  QuotientGroup.lift _ ((finiteLabel d v).comp (IdeleGroup.finiteComponent v)) (by
    intro x hx
    apply (finiteLabel_one d v _).mpr
    exact finiteComponent_mem_localTensorNorm_range_of_mem_relativeNorm_range x
      ((label_eq_one d x).mp ((QuotientGroup.eq_one_iff _).mpr hx)) v)

theorem infinitePart_label (v : InfinitePlace K) (x : IdeleGroup K) :
    infinitePart d v (label d x) = infiniteLabel d v (IdeleGroup.infiniteComponent v x) := rfl

theorem finitePart_label (v : FinitePlace K) (x : IdeleGroup K) :
    finitePart d v (label d x) = finiteLabel d v (IdeleGroup.finiteComponent v x) := rfl

theorem sign_infinitePart_one (v : InfinitePlace K) (q : IdeleLabels d) :
    sgn d (infinitePart d v q) = 1 ↔ infinitePart d v q = 1 := by
  obtain ⟨x, rfl⟩ := label_surjective d q
  rw [infinitePart_label, sign_infiniteLabel_one]

theorem sign_finitePart_one (v : FinitePlace K) (q : IdeleLabels d) :
    sgn d (finitePart d v q) = 1 ↔ finitePart d v q = 1 := by
  obtain ⟨x, rfl⟩ := label_surjective d q
  rw [finitePart_label, sign_finiteLabel_one]

variable {I : Type*} (r : I ↪ RealPlace K) [∀ i, Fact (¬ IsSquare (radicands r d i))]

theorem selected_ramified (i : I) :
    (chosenInfinitePlaceAbove (L := Extension d) (r i).val).IsRamified K := by
  have h : (quadraticPlace r d i).comap (algebraMap K (Extension d)) = (r i).val := by
    ext x
    exact quadraticPlace_base r d i x
  rw [NumberField.InfinitePlace.isRamified_iff, chosenInfinitePlaceAbove_comap]
  obtain ⟨σ, hσ⟩ := NumberField.InfinitePlace.exists_smul_eq_of_comap_eq
    (h.trans (chosenInfinitePlaceAbove_comap (L := Extension d) (r i).val).symm)
  exact ⟨hσ ▸ NumberField.InfinitePlace.isComplex_smul_iff.mpr (quadraticPlace_isComplex r d i),
    (r i).property⟩

theorem sign_at_real (i : I) : sgn d (infiniteLabel d (r i).val (-1)) = -1 := by
  rw [infiniteLabel, MonoidHom.comp_apply, sign_label]
  exact quadraticIdeleNormSign_infinitePlaceIdele_neg_one K (Extension d) (r i).val
    (selected_ramified d r i)

end Langlands.Endoscopy.EllipticSL2.RealSheets.ProductRows.Arithmetic.Determinant
