import Langlands.GroupScheme.Loop.Framed
import Langlands.GroupScheme.IntegralModel
import Langlands.GroupScheme.Rational.ParabolicWhiteheadIsomorphism

/-! # Loop points from a generic identification of an integral group model -/

noncomputable section
set_option autoImplicit false

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj CategoryTheory.Obj

namespace Langlands.GroupScheme.Loop

variable {K : Type u} [Field K]
  {T : GroupScheme (Spec (CommRingCat.of (LaurentSeries K)))}
  (M : IntegralModel (PowerSeries K) (LaurentSeries K) T)

local notation "k₀" => CommRingCat.of K
local notation "A" => CommAlgCat.of K K

private theorem map_self (K : Type u) [Field K] :
    PowerSeries.map (algebraMap K K) = RingHom.id (PowerSeries K) := by
  ext f n
  rfl

private def discSelf (K : Type u) [Field K] :
    discSpec (k := CommRingCat.of K) (CommAlgCat.of K K) ≅
      Over.mk (𝟙 (Spec (CommRingCat.of (PowerSeries K)))) :=
  Over.isoMk (Iso.refl _) (by
    change 𝟙 _ ≫ 𝟙 _ = Spec.map (CommRingCat.ofHom (PowerSeries.map (algebraMap K K)))
    rw [Category.id_comp, map_self, CommRingCat.ofHom_id, Spec.map_id])

private def puncturedSelf (K : Type u) [Field K] :
    puncturedSpec (k := CommRingCat.of K) (CommAlgCat.of K K) ≅
      Over.mk (Spec.algebraMap (PowerSeries K) (LaurentSeries K)) :=
  Over.isoMk (Iso.refl _) (by
    change 𝟙 _ ≫ Spec.algebraMap (PowerSeries K) (LaurentSeries K) = Spec.map (CommRingCat.ofHom
      ((algebraMap (PowerSeries K) (LaurentSeries K)).comp (PowerSeries.map (algebraMap K K))))
    rw [Category.id_comp, map_self, RingHom.comp_id])

private def precomp {S : Scheme.{u}} {U V : Over S} (G : GroupScheme S) (i : U ≅ V) :
    (V ⟶ G.X) ≃* (U ⟶ G.X) where
  toFun x := i.hom ≫ x
  invFun x := i.inv ≫ x
  left_inv x := by simp
  right_inv x := by simp
  map_mul' _ _ := MonObj.comp_mul _ _ _

/-- Integral sections are precisely positive loops over the ground field. -/
def sectionPositiveEquiv :
    M.integralSections ≃* (positive (k := k₀) M.group).obj A :=
  precomp M.group (discSelf K)

/-- Rational points of the identified generic fibre as ground-field loops. -/
def rationalLoopEquiv :
    rationalPoints T ≃* (loop (k := k₀) M.group).obj A :=
  (rationalPoints.mapEquiv M.genericIso.symm).trans
    ((baseChangeBasePointsEquiv (Spec.algebraMap (PowerSeries K) (LaurentSeries K)) M.group).trans
      (precomp M.group (puncturedSelf K)))

theorem rationalLoopEquiv_integral (x : M.integralSections) :
    rationalLoopEquiv M (M.integralPointMap x) =
      (inclusion (k := k₀) M.group).app A (sectionPositiveEquiv M x) := by
  let b := Spec.algebraMap (PowerSeries K) (LaurentSeries K)
  have he : rationalPoints.map M.genericIso.inv (M.integralPointMap x) =
      baseChangeSectionHom b M.group x := by
    change (_ ≫ M.genericIso.hom.hom.hom) ≫ M.genericIso.inv.hom.hom = _
    rw [Category.assoc, ← Grp.comp_hom_hom, Iso.hom_inv_id]
    exact Category.comp_id _
  change (puncturedSelf K).hom ≫ baseChangeBasePointsEquiv b M.group
    (rationalPoints.map M.genericIso.inv (M.integralPointMap x)) =
      puncture (k := k₀) A ≫ (discSelf K).hom ≫ x
  rw [he]
  apply Over.OverMorphism.ext
  rw [Over.comp_left, baseChangeBasePointsEquiv_left, baseChangeSectionHom_fst,
    Over.comp_left, Over.comp_left]
  change 𝟙 _ ≫ b ≫ x.left = b ≫ 𝟙 _ ≫ x.left
  simp

theorem rationalLoopEquiv_mem_integral_iff (x : rationalPoints T) :
    rationalLoopEquiv M x ∈ integral (k := k₀) M.group A ↔ x ∈ M.integralPoints := by
  constructor
  · rintro ⟨y, hy⟩
    obtain ⟨z, rfl⟩ := (sectionPositiveEquiv M).surjective y
    exact ⟨z, (rationalLoopEquiv M).injective ((rationalLoopEquiv_integral M z).trans hy)⟩
  · rintro ⟨y, rfl⟩
    exact ⟨sectionPositiveEquiv M y, (rationalLoopEquiv_integral M y).symm⟩

variable {Λ : Type*} [Group Λ] (v : rationalPoints T →* Λ)

/-- Transport a homomorphism on the generic points to ground-field loops. -/
def loopValuation : (loop (k := k₀) M.group).obj A →* Λ :=
  v.comp (rationalLoopEquiv M).symm.toMonoidHom

theorem loopValuation_surjective (hv : Function.Surjective v) :
    Function.Surjective (loopValuation M v) :=
  hv.comp (rationalLoopEquiv M).symm.surjective

theorem loopValuation_ker (hv : v.ker = M.integralPoints) :
    (loopValuation M v).ker = integral (k := k₀) M.group A := by
  ext x
  obtain ⟨x, rfl⟩ := (rationalLoopEquiv M).surjective x
  rw [rationalLoopEquiv_mem_integral_iff, ← hv]
  change v ((rationalLoopEquiv M).symm (rationalLoopEquiv M x)) = 1 ↔ v x = 1
  rw [MulEquiv.symm_apply_apply]

end Langlands.GroupScheme.Loop
