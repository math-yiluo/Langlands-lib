import Langlands.Shimura.Unitary.HarrisClozelRealBaseInfinity
import Langlands.Shimura.Unitary.DivisionAdelicInvolutionRational
import Langlands.Shimura.Unitary.DivisionInfiniteInvolution
import Langlands.Global.AdelicLocalInclusion

/-! # Local action of the division twist over the totally real field -/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 4096
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 500000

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
local notation "regroupInf" => divisionRealBaseInfiniteEquiv (E := E) (F := F) (A := A)
local notation "coord" => divisionAdelicTensorUnitsEquiv (E := E) (F := F) (A := A)
local notation "chart" => FiniteAlgebraUnits.affinePointsEquiv (Module.finBasis E A)

variable [IsTotallyReal E] [IsTotallyComplex F] [Algebra.IsQuadraticExtension E F]
  {n : ℕ} (D : CentralSimpleUnitaryData E F A n)

/-- The division twist transported to adeles over the totally real base. -/
def divisionRealBaseTwist : AdelicGroupPoints E Ge ≃ₜ* AdelicGroupPoints E Ge :=
  (regroup).symm.trans ((divisionAdelicInvolutionContinuous D).trans regroup)

theorem divisionRealBaseTwist_apply (x : AdelicGroupPoints F Gd) :
    divisionRealBaseTwist D (regroup x) = regroup (divisionAdelicInvolution D x) := by
  change regroup (divisionAdelicInvolution D ((regroup).symm (regroup x))) = _
  rw [ContinuousMulEquiv.symm_apply_apply]

private def twistAt (v : Place E) : PlaceGroupPoints E Ge v ≃* PlaceGroupPoints E Ge v :=
  (chart (placeCompletion E v)).trans
    ((D.involution.baseChange (placeCompletion E v)).inverseUnits.trans
      (chart (placeCompletion E v)).symm)

private theorem atPlace_twist (v : Place E) (y : AdelicGroupPoints E Ge) :
    atPlace E Ge v (divisionRealBaseTwist D y) = twistAt D v (atPlace E Ge v y) := by
  obtain ⟨x, rfl⟩ := (regroup).surjective y
  rw [divisionRealBaseTwist_apply]
  apply (chart (placeCompletion E v)).injective
  change _ = (chart (placeCompletion E v)) ((chart (placeCompletion E v)).symm
    ((D.involution.baseChange (placeCompletion E v)).inverseUnits
      (chart (placeCompletion E v) (atPlace E Ge v (regroup x)))))
  rw [MulEquiv.apply_symm_apply, divisionRealBaseAdelicEquiv_atPlace,
    divisionRealBaseAdelicEquiv_atPlace, divisionAdelicTensorUnitsEquiv_involution]
  apply Units.ext
  change AlgebraInvolution.changeCoefficients (A := A) (adeleProjection E v)
      ((D.involution.baseChange (Adeles E)) (((coord x)⁻¹ : (Adeles E ⊗[E] A)ˣ) : Adeles E ⊗[E] A)) =
    D.involution.baseChange (placeCompletion E v)
      (((Units.map (AlgebraInvolution.changeCoefficients (A := A)
        (adeleProjection E v)).toMonoidHom (coord x))⁻¹ :
          (placeCompletion E v ⊗[E] A)ˣ) : placeCompletion E v ⊗[E] A)
  rw [AlgebraInvolution.changeCoefficients_involution, Units.coe_map_inv]
  rfl

open _root_.AlgebraicGeometry _root_.CategoryTheory

private theorem continuous_of_projection {K : Type} [Field K] [NumberField K]
    {G : GroupScheme (Spec (CommRingCat.of K))}
    [IsAffine G.X.left] (v : Place K)
    (T : AdelicGroupPoints K G ≃ₜ* AdelicGroupPoints K G)
    (t : PlaceGroupPoints K G v ≃* PlaceGroupPoints K G v)
    (h : ∀ y, atPlace K G v (T y) = t (atPlace K G v y)) : Continuous t := by
  refine ((atPlace K G v).continuous.comp
    (T.continuous.comp (continuous_ofPlace K G v))).congr ?_
  intro x
  exact (h _).trans (congrArg t (atPlace_ofPlace_same K G v x))

private theorem continuous_twistAt (v : Place E) : Continuous (twistAt D v) :=
  continuous_of_projection v (divisionRealBaseTwist D) (twistAt D v) (atPlace_twist D v)


private theorem twistAt_symm (v : Place E) (x : PlaceGroupPoints E Ge v) :
    twistAt D v x = (twistAt D v).symm x := by
  apply (twistAt D v).injective
  rw [MulEquiv.apply_symm_apply, ← atPlace_ofPlace_same E Ge v x, ← atPlace_twist,
    ← atPlace_twist]
  obtain ⟨y, hy⟩ := (regroup).surjective (ofPlace E Ge v x)
  rw [← hy, divisionRealBaseTwist_apply, divisionRealBaseTwist_apply,
    divisionAdelicInvolution_involutive]

/-- The extension of the involution followed by inversion in point coordinates. -/
def divisionRealBaseLocalTwist (v : Place E) :
    PlaceGroupPoints E Ge v ≃ₜ* PlaceGroupPoints E Ge v where
  toMulEquiv := twistAt D v
  continuous_toFun := continuous_twistAt D v
  continuous_invFun := (continuous_twistAt D v).congr (twistAt_symm D v)

theorem divisionRealBaseLocalTwist_units (v : Place E) (x : PlaceGroupPoints E Ge v) :
    chart (placeCompletion E v) (divisionRealBaseLocalTwist D v x) =
      (D.involution.baseChange (placeCompletion E v)).inverseUnits
        (chart (placeCompletion E v) x) :=
  MulEquiv.apply_symm_apply _ _

theorem atPlace_divisionRealBaseTwist (v : Place E) (y : AdelicGroupPoints E Ge) :
    atPlace E Ge v (divisionRealBaseTwist D y) =
      divisionRealBaseLocalTwist D v (atPlace E Ge v y) := atPlace_twist D v y

theorem divisionRealBaseTwist_ofPlace (v : Place E) (x : PlaceGroupPoints E Ge v) :
    divisionRealBaseTwist D (ofPlace E Ge v x) =
      ofPlace E Ge v (divisionRealBaseLocalTwist D v x) := by
  apply ext_atPlace E Ge
  intro w
  rw [atPlace_divisionRealBaseTwist]
  by_cases hw : w = v
  · subst w
    rw [atPlace_ofPlace_same, atPlace_ofPlace_same]
  · rw [atPlace_ofPlace_of_ne E Ge v w hw, map_one, atPlace_ofPlace_of_ne E Ge v w hw]

/-- The product of the local twists on the full infinite group. -/
def divisionRealBaseInfiniteTwist :
    InfiniteAdelicGroupPoints E Ge ≃ₜ* InfiniteAdelicGroupPoints E Ge := by
  let e := InfiniteAdelicGroupPoints.completions E Ge
  let t (w : NumberField.InfinitePlace E) := divisionRealBaseLocalTwist D (.inl w)
  exact e.trans (ContinuousMulEquiv.trans
    { toMulEquiv := MulEquiv.piCongrRight fun w => (t w).toMulEquiv
      continuous_toFun := continuous_pi fun w => (t w).continuous.comp (continuous_apply w)
      continuous_invFun := continuous_pi fun w => (t w).symm.continuous.comp (continuous_apply w) }
    e.symm)

private theorem infinite_component_twist (w : NumberField.InfinitePlace E) (x : InfiniteAdelicGroupPoints E Ge) :
    InfiniteAdelicGroupPoints.atPlace E Ge w (divisionRealBaseInfiniteTwist D x) =
      divisionRealBaseLocalTwist D (.inl w) (InfiniteAdelicGroupPoints.atPlace E Ge w x) := by
  let e := InfiniteAdelicGroupPoints.completions E Ge
  let t (w : NumberField.InfinitePlace E) := divisionRealBaseLocalTwist D (.inl w)
  exact congrFun (e.apply_symm_apply (fun i => t i (e x i))) w

theorem infinite_divisionRealBaseTwist (x : AdelicGroupPoints E Ge) :
    infinite E Ge (divisionRealBaseTwist D x) = divisionRealBaseInfiniteTwist D (infinite E Ge x) := by
  apply (InfiniteAdelicGroupPoints.completions E Ge).injective
  funext w
  change InfiniteAdelicGroupPoints.atPlace E Ge w _ = InfiniteAdelicGroupPoints.atPlace E Ge w _
  rw [infinite_component_twist, ← atInfinitePlace_eq_atPlace_infinite,
    ← atInfinitePlace_eq_atPlace_infinite]
  exact atPlace_divisionRealBaseTwist D (.inl w) x

theorem divisionRealBaseTwist_ofInfinite (x : InfiniteAdelicGroupPoints E Ge) :
    divisionRealBaseTwist D (ofInfinite E Ge x) =
      ofInfinite E Ge (divisionRealBaseInfiniteTwist D x) := by
  apply ext_atPlace E Ge
  rintro (w | v)
  · change atInfinitePlace E Ge w _ = atInfinitePlace E Ge w _
    rw [atInfinitePlace_eq_atPlace_infinite, atInfinitePlace_eq_atPlace_infinite,
      infinite_divisionRealBaseTwist, infinite_ofInfinite, infinite_ofInfinite]
  · rw [atPlace_divisionRealBaseTwist]
    have hv (y : InfiniteAdelicGroupPoints E Ge) :
        atPlace E Ge (.inr v) (ofInfinite E Ge y) = 1 := by
      change atFinitePlace E Ge v _ = _
      rw [atFinitePlace_eq_finite, finite_ofInfinite, map_one]
    rw [hv, map_one, hv]

/-- The infinite product twist agrees with the CM infinite twist after regrouping. -/
theorem divisionRealBaseInfiniteTwist_apply (x : InfiniteAdelicGroupPoints F Gd) :
    divisionRealBaseInfiniteTwist D (regroupInf x) = regroupInf (divisionInfiniteInvolution D x) := by
  apply Function.LeftInverse.injective (infinite_ofInfinite E Ge)
  rw [← divisionRealBaseTwist_ofInfinite, ← divisionRealBaseAdelicEquiv_ofInfinite,
    divisionRealBaseTwist_apply, divisionAdelicInvolution_ofInfinite,
    divisionRealBaseAdelicEquiv_ofInfinite]

end Langlands.Shimura.HarrisClozel
