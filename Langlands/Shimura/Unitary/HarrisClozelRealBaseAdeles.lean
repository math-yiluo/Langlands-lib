import Langlands.Shimura.Unitary.HarrisClozelFiniteCoordinates
import Langlands.Shimura.Unitary.HarrisClozelAdelicTensorTopology

/-! # The division group over the totally real subfield

The inverse involution can exchange CM places over a finite place of the real
subfield. Collecting these places gives one local group on which it acts. -/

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
local notation "coord" => divisionAdelicTensorUnitsEquiv (E := E) (F := F) (A := A)
local notation "ecoord" =>
  FiniteAlgebraUnits.affinePointsEquiv (Module.finBasis E A) (CommAlgCat.of E (Adeles E))

private local instance : TopologicalSpace (Adeles E ⊗[E] A) := moduleTopology (Adeles E) _
private local instance : IsModuleTopology (Adeles E) (Adeles E ⊗[E] A) := ⟨rfl⟩
private local instance : TopologicalSpace (Adeles F ⊗[F] A) := moduleTopology (Adeles F) _
private local instance : IsModuleTopology (Adeles F) (Adeles F ⊗[F] A) := ⟨rfl⟩

/-- The adelic isomorphism induced by restriction of scalars from `F` to `E`. -/
def divisionRealBaseAdelicEquiv : AdelicGroupPoints F Gd ≃ₜ* AdelicGroupPoints E Ge :=
  ((FiniteAlgebraUnits.affinePointsContinuousEquiv (Module.finBasis F A)
    (R := Adeles F)).trans
      (adelicTensorUnitsEquiv (divisionTensorAdelesEquiv E F A).toRingEquiv
        (fun x a => divisionTensorAdelesEquiv_tmul x a)).symm).trans
    (FiniteAlgebraUnits.affinePointsContinuousEquiv (Module.finBasis E A) (R := Adeles E)).symm

local notation "regroup" => divisionRealBaseAdelicEquiv (E := E) (F := F) (A := A)

theorem divisionRealBaseAdelicEquiv_units (x : AdelicGroupPoints F Gd) :
    ecoord (regroup x) = coord x := by
  change ecoord ((ecoord).symm _) = _
  rw [MulEquiv.apply_symm_apply]
  rfl

/-- Evaluation after restriction of scalars projects the `E`-adelic tensor. -/
theorem divisionRealBaseAdelicEquiv_atPlace (v : Place E) (x : AdelicGroupPoints F Gd) :
    FiniteAlgebraUnits.affinePointsEquiv (Module.finBasis E A) (placeCompletion E v)
        (atPlace E Ge v (regroup x)) =
      Units.map (AlgebraInvolution.changeCoefficients (A := A)
        (adeleProjection E v)).toMonoidHom (coord x) := by
  rw [← divisionRealBaseAdelicEquiv_units]
  exact FiniteAlgebraUnits.affinePointsEquiv_naturality (Module.finBasis E A)
    (CommAlgCat.ofHom (adeleProjection E v)) (regroup x)

/-- Restriction of scalars at a finite place, with one component per CM place. -/
def divisionRealBaseFactors (v : Global.FinitePlace E) :
    PlaceGroupPoints E Ge (.inr v) ≃ₜ*
      ∀ w : FinitePlacesAbove F v, PlaceGroupPoints F Gd (.inr w.1) :=
  (FiniteAlgebraUnits.affinePointsContinuousEquiv (R := v.adicCompletion E)
    (Module.finBasis E A)).trans (finiteDivisionFactors (F := F) (A := A) v)

omit [FiniteDimensional F A] [FiniteDimensional E A] in
private theorem factor_projection (v : Global.FinitePlace E) (w : FinitePlacesAbove F v)
    (z : Adeles E ⊗[E] A) :
    PlaceTensor.placeTensorEquiv v A
        (AlgebraInvolution.changeCoefficients (adeleProjection E (.inr v)) z) w =
      AlgebraInvolution.changeCoefficients (adeleProjection F (.inr w.1))
        (divisionTensorAdelesEquiv E F A z) := by
  induction z using TensorProduct.inductionOn with
  | add z t hz ht => simp only [map_add, Pi.add_apply, hz, ht]
  | tmul x a =>
    rw [divisionTensorAdelesEquiv_tmul, AlgebraInvolution.changeCoefficients_tmul,
      AlgebraInvolution.changeCoefficients_tmul, PlaceTensor.placeTensorEquiv_tmul]
    obtain ⟨p, hp⟩ := w
    have h : p.under (𝓞 E) = v := finitePlacesAbove_under v ⟨p, hp⟩
    subst v
    rfl

/-- The finite projections of the regrouped point recover the original components. -/
theorem divisionRealBaseFactors_atPlace (v : Global.FinitePlace E) (w : FinitePlacesAbove F v)
    (x : AdelicGroupPoints F Gd) :
    divisionRealBaseFactors (F := F) (A := A) v (atPlace E Ge (.inr v) (regroup x)) w =
      atPlace F Gd (.inr w.1) x := by
  let e := FiniteAlgebraUnits.affinePointsEquiv (Module.finBasis F A)
    (placeCompletion F (.inr w.1))
  apply e.injective
  change e (e.symm _) = _
  rw [MulEquiv.apply_symm_apply]
  apply Units.ext
  change PlaceTensor.placeTensorEquiv v A
    (FiniteAlgebraUnits.affinePointsEquiv (Module.finBasis E A) (placeCompletion E (.inr v))
      (atPlace E Ge (.inr v) (regroup x))).val w =
      (FiniteAlgebraUnits.affinePointsEquiv (Module.finBasis F A) (placeCompletion F (.inr w.1))
        (atPlace F Gd (.inr w.1) x)).val
  rw [divisionRealBaseAdelicEquiv_atPlace]
  refine (factor_projection v w (coord x).val).trans ?_
  rw [divisionAdelicTensorUnitsEquiv_atPlace_val (E := E), ← divisionTensorAdelesEquiv_place]

end Langlands.Shimura.HarrisClozel
