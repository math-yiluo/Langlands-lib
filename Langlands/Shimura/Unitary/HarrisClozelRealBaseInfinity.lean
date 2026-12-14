import Langlands.Shimura.Unitary.HarrisClozelRealBaseAdeles
import Langlands.Global.AdelicOpenIwasawaCompact

/-! # Infinite points under restriction of scalars for the Harris division group -/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 4096
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 2400000

open NumberField Langlands.Global Langlands.Global.AdelicGroupPoints
open Langlands.GroupScheme Langlands.ClassFieldTheory.Global
open Langlands.Global.AdelicFunctoriality
open scoped TensorProduct CategoryTheory.MonObj NumberField

namespace Langlands.Shimura.HarrisClozel
open scoped PlaceFactor

variable {E F A : Type} [Field E] [NumberField E] [Field F] [NumberField F]
  [Algebra E F] [Algebra E (Adeles F)] [IsScalarTower E F (Adeles F)]
  [DivisionRing A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [FiniteDimensional F A] [FiniteDimensional E A]

local notation "Gd" => divisionGroup (E := F) (A := A)
local notation "Ge" => divisionGroup (E := E) (A := A)

local notation "regroup" => divisionRealBaseAdelicEquiv (E := E) (F := F) (A := A)

/-- The component at any place of `F` depends only on the regrouped component
at the place below it, including at archimedean places. -/
theorem divisionRealBaseAdelicEquiv_atPlace_congr (p : Place F) {x y : AdelicGroupPoints F Gd}
    (h : atPlace E Ge (Global.restrictPlace E F p) (regroup x) =
      atPlace E Ge (Global.restrictPlace E F p) (regroup y)) :
    atPlace F Gd p x = atPlace F Gd p y := by
  have he := congrArg (FiniteAlgebraUnits.affinePointsEquiv (Module.finBasis E A)
    (placeCompletion E (Global.restrictPlace E F p))) h
  rw [divisionRealBaseAdelicEquiv_atPlace, divisionRealBaseAdelicEquiv_atPlace] at he
  apply (FiniteAlgebraUnits.affinePointsEquiv (Module.finBasis F A) (placeCompletion F p)).injective
  apply Units.ext
  rw [divisionAdelicTensorUnitsEquiv_atPlace_val (E := E),
    divisionAdelicTensorUnitsEquiv_atPlace_val (E := E)]
  exact congrArg (divisionPlaceTensorMap p) (congrArg Units.val he)

/-- Restriction of scalars commutes with replacing all finite components by the identity. -/
theorem divisionRealBaseAdelicEquiv_project_infinite (x : AdelicGroupPoints F Gd) :
    regroup (ofInfinite F Gd (infinite F Gd x)) =
      ofInfinite E Ge (infinite E Ge (regroup x)) := by
  have hfin (v : Global.FinitePlace E) :
      atPlace E Ge (.inr v) (regroup (ofInfinite F Gd (infinite F Gd x))) =
        atPlace E Ge (.inr v) (ofInfinite E Ge (infinite E Ge (regroup x))) := by
    have hv (y : InfiniteAdelicGroupPoints E Ge) :
        atPlace E Ge (.inr v) (ofInfinite E Ge y) = 1 := by
      change atFinitePlace E Ge v _ = _
      rw [atFinitePlace_eq_finite, finite_ofInfinite, map_one]
    rw [hv]
    apply (divisionRealBaseFactors (F := F) (A := A) v).injective
    funext w
    rw [divisionRealBaseFactors_atPlace, map_one]
    change atFinitePlace F Gd w.1 _ = 1
    rw [atFinitePlace_eq_finite, finite_ofInfinite, map_one]
  apply (regroup).symm.injective
  rw [ContinuousMulEquiv.symm_apply_apply]
  apply ext_atPlace F Gd
  rintro (w | w)
  · have hw : atPlace F Gd (.inl w) (ofInfinite F Gd (infinite F Gd x)) =
        atPlace F Gd (.inl w) x := by
      change atInfinitePlace F Gd w _ = atInfinitePlace F Gd w _
      rw [atInfinitePlace_eq_atPlace_infinite, infinite_ofInfinite,
        atInfinitePlace_eq_atPlace_infinite]
    rw [hw]
    apply divisionRealBaseAdelicEquiv_atPlace_congr (E := E)
    rw [ContinuousMulEquiv.apply_symm_apply]
    let v := w.comap (algebraMap E F)
    change atInfinitePlace E Ge v _ = atInfinitePlace E Ge v _
    rw [atInfinitePlace_eq_atPlace_infinite, atInfinitePlace_eq_atPlace_infinite,
      infinite_ofInfinite]
  · apply divisionRealBaseAdelicEquiv_atPlace_congr (E := E)
    rw [ContinuousMulEquiv.apply_symm_apply]
    exact hfin _

/-- The induced topological group isomorphism at infinity. -/
def divisionRealBaseInfiniteEquiv :
    InfiniteAdelicGroupPoints F Gd ≃ₜ* InfiniteAdelicGroupPoints E Ge where
  toFun x := infinite E Ge (regroup (ofInfinite F Gd x))
  invFun y := infinite F Gd ((regroup).symm (ofInfinite E Ge y))
  map_mul' x y := by simp only [map_mul]
  left_inv x := by
    dsimp only
    rw [← divisionRealBaseAdelicEquiv_project_infinite, ContinuousMulEquiv.symm_apply_apply,
      infinite_ofInfinite, infinite_ofInfinite]
  right_inv y := by
    dsimp only
    rw [divisionRealBaseAdelicEquiv_project_infinite, ContinuousMulEquiv.apply_symm_apply,
      infinite_ofInfinite, infinite_ofInfinite]
  continuous_toFun := (infinite E Ge).continuous.comp
    ((regroup).continuous.comp (ofInfinite F Gd).continuous)
  continuous_invFun := (infinite F Gd).continuous.comp
    ((regroup).symm.continuous.comp (ofInfinite E Ge).continuous)

local notation "regroupInf" => divisionRealBaseInfiniteEquiv (E := E) (F := F) (A := A)

theorem divisionRealBaseAdelicEquiv_ofInfinite (x : InfiniteAdelicGroupPoints F Gd) :
    regroup (ofInfinite F Gd x) = ofInfinite E Ge (regroupInf x) := by
  have h := divisionRealBaseAdelicEquiv_project_infinite (E := E) (ofInfinite F Gd x)
  rw [infinite_ofInfinite] at h
  exact h

theorem infinite_divisionRealBaseAdelicEquiv (x : AdelicGroupPoints F Gd) :
    infinite E Ge (regroup x) = regroupInf (infinite F Gd x) := by
  have h := divisionRealBaseAdelicEquiv_project_infinite (E := E) x
  rw [divisionRealBaseAdelicEquiv_ofInfinite] at h
  exact (Function.LeftInverse.injective (infinite_ofInfinite E Ge)) h.symm

end Langlands.Shimura.HarrisClozel
