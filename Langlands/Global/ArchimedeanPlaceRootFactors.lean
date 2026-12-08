import Langlands.Global.ArchimedeanPlaceModel
import Langlands.GroupScheme.Rational.GeneralLinearCharacterMatrices
import Langlands.Geometry.Building.DepthZero.GeneralLinear.Generation

/-! # Adelic root and diagonal elements at one infinite place -/

noncomputable section

open NumberField
open scoped Classical

namespace Langlands.Global.ArchimedeanPlaceModel

open Langlands.Geometry.Building.GeneralLinearParahoric (transvectionUnit coe_transvectionUnit)
open Langlands.GroupScheme.GeneralLinear (diagonalMatrixUnits diagonalMatrixUnits_val)

set_option autoImplicit false

variable {F : Type*} [Field F] [NumberField F] {𝕜 : Type} [RCLike 𝕜]
  (P : ArchimedeanPlaceModel F 𝕜) {n : ℕ}

/-- An additive parameter at one infinite place, with zero elsewhere. -/
def rootAdele (x : 𝕜) : Adeles F := (Pi.single P.place (P.ringEquiv.symm x), 0)

theorem continuous_rootAdele : Continuous P.rootAdele := by
  have h : Continuous (fun x : 𝕜 => Pi.single P.place (P.ringEquiv.symm x)) := by
    apply continuous_pi
    intro v
    by_cases hv : v = P.place
    · subst v
      simpa only [Pi.single_eq_same] using P.isometry_ringEquiv_symm.continuous
    · simpa only [Pi.single_eq_of_ne hv] using
        (continuous_const : Continuous (fun _ : 𝕜 => (0 : v.Completion)))
  exact h.prodMk continuous_const

/-- A unit parameter at one infinite place, with one elsewhere. -/
def unitIdele : 𝕜ˣ →ₜ* Ideles F :=
  (infiniteIdeleInclusion F P.place).comp
    { toMonoidHom := Units.map P.ringEquiv.symm.toMonoidHom
      continuous_toFun := P.isometry_ringEquiv_symm.continuous.units_map _ }

private theorem eq_inclusion_of_components
    {g : AdelicGL F n} {a : Langlands.GeneralLinear n 𝕜}
    (hfin : AdelicGL.finite F n g = 1) (hhere : P.component g = a)
    (haway : ∀ v : InfinitePlace F, v ≠ P.place → completionComponent v g = 1) :
    P.inclusion n a = g := by
  apply ext_components ((P.finite_inclusion a).trans hfin.symm)
  intro v
  by_cases hv : v = P.place
  · subst v
    have h := (P.component_inclusion a).trans hhere.symm
    apply Matrix.GeneralLinearGroup.ext
    intro i j
    exact P.ringEquiv.injective (congrArg (fun m : Langlands.GeneralLinear n 𝕜 => m i j) h)
  · exact (P.completionComponent_inclusion_of_ne a hv).trans (haway v hv).symm

private theorem map_transvection {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) {i j : Fin n} (hij : i ≠ j) (x : R) :
    Matrix.GeneralLinearGroup.map f (transvectionUnit hij x) = transvectionUnit hij (f x) := by
  apply Matrix.GeneralLinearGroup.ext
  intro a b
  rw [Matrix.GeneralLinearGroup.map_apply]
  change f ((transvectionUnit hij x).val a b) = (transvectionUnit hij (f x)).val a b
  rw [coe_transvectionUnit, coe_transvectionUnit]
  simp only [Matrix.transvection, Matrix.add_apply, map_add, Matrix.one_apply, Matrix.single_apply]
  congr 1 <;> split <;> simp

private theorem transvectionUnit_zero {R : Type*} [CommRing R] {i j : Fin n} (hij : i ≠ j) :
    transvectionUnit hij (0 : R) = 1 := by
  apply Units.ext
  rw [coe_transvectionUnit, Matrix.transvection_zero]
  rfl

/-- Insertion into the adelic group sends a transvection to the transvection with
its parameter supported at the chosen infinite place. -/
theorem inclusion_transvectionUnit {i j : Fin n} (hij : i ≠ j) (x : 𝕜) :
    P.inclusion n (transvectionUnit hij x) = transvectionUnit hij (P.rootAdele x) := by
  apply P.eq_inclusion_of_components
  · change Matrix.GeneralLinearGroup.map (RingHom.snd _ _) (transvectionUnit hij (P.rootAdele x)) = 1
    rw [map_transvection]
    exact transvectionUnit_zero hij
  · change Matrix.GeneralLinearGroup.map P.ringEquiv.toRingHom
      (Matrix.GeneralLinearGroup.map (infiniteProjection F P.place)
        (transvectionUnit hij (P.rootAdele x))) = _
    rw [map_transvection, map_transvection]
    change transvectionUnit hij (P.ringEquiv (Pi.single P.place (P.ringEquiv.symm x) P.place)) = _
    rw [Pi.single_eq_same, RingEquiv.apply_symm_apply]
  · intro v hv
    change Matrix.GeneralLinearGroup.map (infiniteProjection F v)
      (transvectionUnit hij (P.rootAdele x)) = 1
    rw [map_transvection]
    change transvectionUnit hij (Pi.single P.place (P.ringEquiv.symm x) v) = 1
    rw [Pi.single_eq_of_ne hv, transvectionUnit_zero]

private theorem idele_snd (a : 𝕜ˣ) : ((P.unitIdele a : Ideles F) : Adeles F).2 = 1 := rfl

private theorem idele_here (a : 𝕜ˣ) :
    P.ringEquiv (((P.unitIdele a : Ideles F) : Adeles F).1 P.place) = (a : 𝕜) := by
  change P.ringEquiv (Pi.mulSingle P.place (P.ringEquiv.symm (a : 𝕜)) P.place) = _
  rw [Pi.mulSingle_eq_same, RingEquiv.apply_symm_apply]

private theorem idele_away (a : 𝕜ˣ) (v : InfinitePlace F) (hv : v ≠ P.place) :
    ((P.unitIdele a : Ideles F) : Adeles F).1 v = 1 := by
  change Pi.mulSingle P.place (P.ringEquiv.symm (a : 𝕜)) v = 1
  rw [Pi.mulSingle_eq_of_ne hv]

/-- Diagonal matrix insertion extends each diagonal unit to an idele supported
multiplicatively at the chosen infinite place. -/
theorem inclusion_diagonalMatrixUnits (d : Fin n → 𝕜ˣ) :
    P.inclusion n (diagonalMatrixUnits 𝕜 d) =
      diagonalMatrixUnits (Adeles F) (fun i => P.unitIdele (d i)) := by
  apply P.eq_inclusion_of_components
  · apply Matrix.GeneralLinearGroup.ext
    intro i j
    change (Matrix.diagonal (fun k => (P.unitIdele (d k) : Adeles F)) i j).2 = (1 : Matrix _ _ _) i j
    by_cases hij : i = j <;> simp [Matrix.one_apply, hij, idele_snd]
  · apply Matrix.GeneralLinearGroup.ext
    intro i j
    change P.ringEquiv ((Matrix.diagonal (fun k => (P.unitIdele (d k) : Adeles F)) i j).1 P.place) =
      Matrix.diagonal (fun k => (d k : 𝕜)) i j
    by_cases hij : i = j
    · simp [hij, idele_here]
    · simp [hij]
      rfl
  · intro v hv
    apply Matrix.GeneralLinearGroup.ext
    intro i j
    change (Matrix.diagonal (fun k => (P.unitIdele (d k) : Adeles F)) i j).1 v = (1 : Matrix _ _ _) i j
    by_cases hij : i = j
    · simp [Matrix.one_apply, hij, idele_away, hv]
    · simp [hij]
      rfl

end Langlands.Global.ArchimedeanPlaceModel
