import Langlands.GroupScheme.IntegralModel.PinnedRealization
import Langlands.Stabilization.Geometric.UnramifiedModelReduction

/-! # Semilinear actions on the points of a pinned integral model -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open Langlands.LocalGalois.Separable
open scoped ValuativeRel CategoryTheory.MonObj

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option maxHeartbeats 800000

universe u

namespace Langlands.GroupScheme

namespace IntegralModel

section Sections

variable {S T U : Scheme.{u}} (H : GroupScheme S) (f : T ⟶ S) (g : U ⟶ T)

/-- Precomposition of a coefficient point, written as a section after base change. -/
def conjugateSection (α : T ⟶ T) (hα : α ≫ f = f)
    (x : Over.mk (𝟙 T) ⟶ ((GroupScheme.baseChange f).obj H).X) :
    Over.mk (𝟙 T) ⟶ ((GroupScheme.baseChange f).obj H).X :=
  (baseChangeBasePointsEquiv f H).symm
    ((Over.homMk α hα : Over.mk f ⟶ Over.mk f) ≫ baseChangeBasePointsEquiv f H x)

theorem conjugateSection_fst (α : T ⟶ T) (hα : α ≫ f = f)
    (x : Over.mk (𝟙 T) ⟶ ((GroupScheme.baseChange f).obj H).X) :
    (conjugateSection H f α hα x).left ≫ pullback.fst H.X.hom f =
      α ≫ x.left ≫ pullback.fst H.X.hom f := by
  rw [← baseChangeBasePointsEquiv_left, conjugateSection, MulEquiv.apply_symm_apply,
    Over.comp_left, baseChangeBasePointsEquiv_left]
  rfl

/-- Forget the two base changes of a section. -/
def sectionProjection
    (x : Over.mk (𝟙 U) ⟶ ((GroupScheme.baseChange g).obj ((GroupScheme.baseChange f).obj H)).X) :
    U ⟶ H.X.left :=
  x.left ≫ pullback.fst ((GroupScheme.baseChange f).obj H).X.hom g ≫ pullback.fst H.X.hom f

theorem sectionProjection_injective : Function.Injective (sectionProjection H f g) :=
  fun {_ _} h => Descent.section_ext_pullback_tower f g H h

/-- Conjugation of sections commutes with extension of scalars whenever the
coefficient endomorphisms respect the tower. -/
theorem sectionProjection_conjugate (α : T ⟶ T) (hα : α ≫ f = f) (β : U ⟶ U)
    (hβ : β ≫ g = g ≫ α) (x : Over.mk (𝟙 T) ⟶ ((GroupScheme.baseChange f).obj H).X) :
    sectionProjection H f g (baseChangeSectionHom g _ (conjugateSection H f α hα x)) =
      β ≫ sectionProjection H f g (baseChangeSectionHom g _ x) := by
  simp only [sectionProjection, ← Category.assoc, baseChangeSectionHom_fst, hβ]
  simp only [Category.assoc, conjugateSection_fst]

end Sections

open GaloisPointComparison

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

local notation "E" => inertiaFixedField F
local notation "R" => fixedFieldIntegers F

/-- The field automorphism restricts to an endomorphism of the valuation ring. -/
def integerEnd (σ : E ≃ₐ[F] E) : R →+* R :=
  (σ.toRingHom.comp (algebraMap R E)).codRestrict (fixedFieldIntegers F).toSubring (by
    intro x
    obtain ⟨y, hy⟩ := (unramifiedIntegerRange_conjugate_iff σ _).mpr ⟨x, rfl⟩
    change σ (algebraMap R E x) ∈ fixedFieldIntegers F
    rw [← hy]
    exact y.property)

theorem spec_integerEnd (σ : E ≃ₐ[F] E) :
    Spec.map (CommRingCat.ofHom σ.toRingHom) ≫ Spec.algebraMap R E =
      Spec.algebraMap R E ≫ Spec.map (CommRingCat.ofHom (integerEnd σ)) :=
  Descent.FiniteUnramified.fixedIntegerBaseAut_generic F σ

/-- A ring endomorphism is automatically linear over a copy of the integers. -/
theorem spec_map_integer_base {A B : Type u} [CommRing A] [CommRing B] [Algebra A B]
    (e : A ≃+* ℤ) (α : B →+* B) :
    Spec.map (CommRingCat.ofHom α) ≫ algebraBaseMap A B = algebraBaseMap A B := by
  have h : α.comp (algebraMap A B) = algebraMap A B := by
    ext x
    obtain ⟨n, rfl⟩ := e.symm.surjective x
    exact DFunLike.congr_fun (Subsingleton.elim ((α.comp (algebraMap A B)).comp e.symm.toRingHom)
        ((algebraMap A B).comp e.symm.toRingHom)) n
  unfold algebraBaseMap
  rw [← Spec.map_comp]
  exact congrArg (fun f : A →+* B => Spec.map (CommRingCat.ofHom f)) h

end IntegralModel

namespace SplitPinning.IntegralRealization

open IntegralModel GaloisPointComparison

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom]

local notation "E" => inertiaFixedField F
local notation "R" => fixedFieldIntegers F

private local instance : IsAffineHom (baseChanged F E G).X.hom :=
  inferInstanceAs (IsAffineHom (pullback.snd G.X.hom (baseMap F E)))

/-- In the coordinates of the integral realization, Galois conjugation is
coefficient conjugation followed by a pinned automorphism of the generic fibre. -/
def CompatibleAction {p : SplitPinning (baseChanged F E G)}
    (D : p.IntegralRealization R) (σ : E ≃ₐ[F] E) : Prop :=
  letI : Algebra D.integral.ring R := D.scalar
  letI : Algebra (D.integral.scalarExtension R).ring E := inferInstanceAs (Algebra R E)
  letI := ((D.integral.scalarExtension R).reductive.isConnectedReductive_algebraMap E).isAffineHom
  let f := algebraBaseMap D.integral.ring R
  let g := algebraBaseMap R E
  ∃ a : ((D.integral.scalarExtension R).fieldPinning E).Iso
      ((D.integral.scalarExtension R).fieldPinning E),
    ∀ x y : rationalPoints ((GroupScheme.baseChange g).obj (D.integral.scalarExtension R).group),
      sectionProjection D.integral.group f g y =
        Spec.map (CommRingCat.ofHom σ.toRingHom) ≫ sectionProjection D.integral.group f g x →
      rationalConjugate F E G σ (rationalPoints.map D.iso.groupIso.hom x) =
        rationalPoints.map D.iso.groupIso.hom (rationalPoints.map a.groupIso.hom y)

end SplitPinning.IntegralRealization

end Langlands.GroupScheme
