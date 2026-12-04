import Nyll.ClassFieldTheory.AlgebraicNumberTheory.AdeleBaseChange
import Nyll.ClassFieldTheory.AlgebraicNumberTheory.Idele.ClassGroup.MathlibComparison

/-! # Relative tensor coordinates of a one-place archimedean idèle -/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false

open NumberField IsDedekindDomain

namespace Langlands.ClassFieldTheory.Global

variable {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L]
  [Algebra K L] [FiniteDimensional K L]

local notation "e" => relativeIdeleBaseChangeMulEquiv (K := K) (L := L)

/-- In the relative adelic tensor of an extension, insert a unit at one
archimedean place of the extension field. -/
def relativeArchimedeanIdele (w : InfinitePlace L) (x : w.Completionˣ) : RelativeIdeleGroup K L :=
  (e).symm (IdeleGroup.infinitePlaceIdele w x)

private theorem relativeIdeleBaseChangeMulEquiv_symm_val (a : IdeleGroup L) :
    ((e).symm a : RelativeAdeleRing K L) =
      adeleToRelativeAdele (K := K) (L := L) (IdeleGroup.equivAdeleRingUnits a).val := by
  let eR := relativeAdeleBaseChangeRingEquiv (K := K) (L := L)
  apply eR.injective
  change eR ((e).symm a : RelativeAdeleRing K L) =
    eR (eR.symm (IdeleGroup.equivAdeleRingUnits a).val)
  rw [eR.apply_symm_apply]
  have h := congrArg Units.val (relativeIdeleBaseChangeMulEquiv_eq_ringUnits ((e).symm a))
  rw [(e).apply_symm_apply] at h
  exact h.symm

/-- The unit inserted at `w` is trivial in the relative tensor at every
archimedean base place other than the one under `w`. -/
theorem relativeArchimedeanIdele_infiniteComponent_eq_one (w : InfinitePlace L)
    (x : w.Completionˣ) (v : InfinitePlace K) (hv : v ≠ infinitePlaceBelow (K := K) w) :
    RelativeIdeleGroup.infiniteComponent (K := K) (L := L) v
      (relativeArchimedeanIdele (K := K) w x) = 1 := by
  apply Units.ext
  rw [RelativeIdeleGroup.infiniteComponent_coe, relativeArchimedeanIdele,
    relativeIdeleBaseChangeMulEquiv_symm_val, adeleToRelativeAdele_infiniteComponent,
    relativeInfiniteTensorPiRingEquiv_symm_apply]
  let eV := infinitePlaceTensorRingEquivAbove (K := K) (L := L) v
  apply eV.injective
  rw [eV.apply_symm_apply, Units.val_one, map_one]
  funext W
  have hW : W.val ≠ w := by
    intro h
    apply hv
    rw [← h, W.property]
  change (IdeleGroup.infiniteComponent W.val (IdeleGroup.infinitePlaceIdele w x) :
    W.val.Completion) = 1
  exact congrArg Units.val (IdeleGroup.infinitePlaceIdele_infiniteComponent_of_ne w W.val x hW)

/-- The relative tensor component of a one-place archimedean idèle at every
finite base place is one. -/
theorem relativeArchimedeanIdele_finiteComponent_eq_one (w : InfinitePlace L)
    (x : w.Completionˣ) (v : HeightOneSpectrum (𝓞 K)) :
    RelativeIdeleGroup.finiteComponent (K := K) (L := L) v
      (relativeArchimedeanIdele (K := K) w x) = 1 := by
  apply Units.ext
  rw [RelativeIdeleGroup.finiteComponent_coe, relativeArchimedeanIdele,
    relativeIdeleBaseChangeMulEquiv_symm_val, adeleToRelativeAdele_finiteComponent,
    relativeFiniteTensorPiRingEquiv_symm_apply]
  let eV := finitePlaceTensorRingEquivAboveAdic (K := K) (L := L) v
  apply eV.injective
  rw [eV.apply_symm_apply, Units.val_one, map_one]
  funext W
  change (IdeleGroup.finiteComponent W.val (IdeleGroup.infinitePlaceIdele w x) :
    W.val.adicCompletion L) = 1
  exact congrArg Units.val (IdeleGroup.infinitePlaceIdele_finiteComponent w W.val x)

end Langlands.ClassFieldTheory.Global
