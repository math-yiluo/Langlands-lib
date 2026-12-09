import Langlands.Shimura.Unitary.HarrisClozelSignAdelicFibre
import Langlands.Shimura.Unitary.HarrisClozelUnitaryAdelicCoordinates
import Langlands.Shimura.Unitary.HarrisClozelAdelicTensorTopology
import Langlands.GroupScheme.FiniteAlgebraUnitPointTopology

/-! # The Harris division group over the rational places

For a CM datum `D : CentralSimpleUnitaryData E F A n`, the division group `G_d` is the unit group
of `A` over the CM field `F`, and its twist `x ↦ σ(x)⁻¹` exchanges the components at the two places
of `F` above a place of `E` split in `F`. The unit group `G_ℚ` of `A` viewed as a `ℚ`-algebra
(`divisionRationalGroup`, with the rational basis of `D`) has the same adelic points:
`divisionRationalAdelicEquiv` is an isomorphism of topological groups `G_d(𝔸_F) ≃ G_ℚ(𝔸_ℚ)`,
read through the coordinates `𝔸_F ⊗_F A ≃ 𝔸_E ⊗_E A ≃ 𝔸_ℚ ⊗_ℚ A`. It carries the twist of `G_d`
to `divisionRationalAdelicTwist`, the inverse of the scalar extension of the rational involution
on `(𝔸_ℚ ⊗_ℚ A)ˣ` (`divisionRationalAdelicEquiv_involution`). This twist is continuous
(`continuous_divisionRationalAdelicTwist`) and acts place by place over `ℚ`: its component at a
place `v` of `ℚ` is `divisionRationalLocalTwist D v`, the inverse of the extended involution on
`(ℚ_v ⊗_ℚ A)ˣ`, a continuous endomorphism of `G_ℚ(ℚ_v)`
(`atPlace_divisionRationalAdelicTwist`). -/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

open CategoryTheory AlgebraicGeometry
open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.Global.AdelicFunctoriality
open Langlands.GroupScheme
open scoped TensorProduct CategoryTheory.MonObj

namespace Langlands.Shimura.HarrisClozel

section RationalPlaces

variable {E F A : Type} [Field E] [NumberField E] [NumberField.IsTotallyReal E]
  [Field F] [NumberField F] [NumberField.IsTotallyComplex F]
  [Algebra E F] [Algebra.IsQuadraticExtension E F]
  [Algebra E (Adeles F)] [IsScalarTower E F (Adeles F)]
  [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A] [FiniteDimensional F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ F A] [Algebra ℚ (Adeles E)]
  {n : ℕ} (D : CentralSimpleUnitaryData E F A n)

/-- The unit group of `A` viewed as a `ℚ`-algebra, the group scheme over `ℚ` attached to the
rational basis of `D`. Its points in a commutative `ℚ`-algebra `R` are the units of `R ⊗_ℚ A`. -/
abbrev divisionRationalGroup : GroupScheme (Spec (CommRingCat.of ℚ)) :=
  FiniteAlgebraUnits.groupScheme D.rationalBasis

local notation "Gd" => divisionGroup (E := F) (A := A)
local notation "GQ" => divisionRationalGroup D
local notation "coord" => divisionAdelicTensorUnitsEquiv (E := E) (F := F) (A := A)
local notation "rcoord" =>
  FiniteAlgebraUnits.affinePointsEquiv D.rationalBasis (CommAlgCat.of ℚ (Adeles ℚ))
local notation "s" => D.involution.baseChange (Adeles E)
local notation "sQ" => D.rationalInvolution.baseChange (Adeles ℚ)

private local instance : TopologicalSpace (Adeles ℚ ⊗[ℚ] A) := moduleTopology (Adeles ℚ) _
private local instance : IsModuleTopology (Adeles ℚ) (Adeles ℚ ⊗[ℚ] A) := ⟨rfl⟩
private local instance : TopologicalSpace (Adeles E ⊗[E] A) := moduleTopology (Adeles E) _
private local instance : IsModuleTopology (Adeles E) (Adeles E ⊗[E] A) := ⟨rfl⟩
private local instance : TopologicalSpace (Adeles F ⊗[F] A) := moduleTopology (Adeles F) _
private local instance : IsModuleTopology (Adeles F) (Adeles F ⊗[F] A) := ⟨rfl⟩
private local instance (v : Place ℚ) : TopologicalSpace (placeCompletion ℚ v ⊗[ℚ] A) :=
  moduleTopology (placeCompletion ℚ v) _
private local instance (v : Place ℚ) : IsModuleTopology (placeCompletion ℚ v)
    (placeCompletion ℚ v ⊗[ℚ] A) := ⟨rfl⟩

/-- The comparison `(𝔸_ℚ ⊗_ℚ A)ˣ ≃ (𝔸_E ⊗_E A)ˣ` of topological groups. -/
def divisionRationalAdelicUnits : (Adeles ℚ ⊗[ℚ] A)ˣ ≃ₜ* (Adeles E ⊗[E] A)ˣ :=
  haveI : FiniteDimensional E A := Module.Finite.trans F A
  adelicTensorUnitsEquiv (rationalTensorAdelesEquiv E A).toRingEquiv
    (rationalTensorAdelesEquiv_tmul E A)

theorem divisionRationalAdelicUnits_val (t : (Adeles ℚ ⊗[ℚ] A)ˣ) :
    ((divisionRationalAdelicUnits (F := F) t : (Adeles E ⊗[E] A)ˣ) : Adeles E ⊗[E] A) =
      rationalTensorAdelesEquiv E A t :=
  rfl

/-- **The division group over the rational places.** The isomorphism of topological groups
`G_d(𝔸_F) ≃ G_ℚ(𝔸_ℚ)` through the coordinates `𝔸_F ⊗_F A ≃ 𝔸_E ⊗_E A ≃ 𝔸_ℚ ⊗_ℚ A`. -/
def divisionRationalAdelicEquiv : AdelicGroupPoints F Gd ≃ₜ* AdelicGroupPoints ℚ GQ :=
  ((FiniteAlgebraUnits.affinePointsContinuousEquiv (Module.finBasis F A)
    (R := Adeles F)).trans
      (adelicTensorUnitsEquiv (divisionTensorAdelesEquiv E F A).toRingEquiv
        (fun x a => divisionTensorAdelesEquiv_tmul x a)).symm).trans
    ((divisionRationalAdelicUnits (F := F)).symm.trans
      (FiniteAlgebraUnits.affinePointsContinuousEquiv D.rationalBasis (R := Adeles ℚ)).symm)

/-- The rational coordinates of the image of a point of `G_d(𝔸_F)` correspond to its real-base
coordinates. -/
theorem divisionRationalAdelicUnits_rcoord (x : AdelicGroupPoints F Gd) :
    divisionRationalAdelicUnits (F := F) (rcoord (divisionRationalAdelicEquiv D x)) = coord x := by
  change divisionRationalAdelicUnits (F := F)
    ((FiniteAlgebraUnits.affinePointsContinuousEquiv D.rationalBasis (R := Adeles ℚ))
      ((FiniteAlgebraUnits.affinePointsContinuousEquiv D.rationalBasis (R := Adeles ℚ)).symm
        ((divisionRationalAdelicUnits (F := F)).symm _))) = _
  rw [ContinuousMulEquiv.apply_symm_apply, ContinuousMulEquiv.apply_symm_apply]
  rfl

/-- The twist of `G_ℚ(𝔸_ℚ)`: in the coordinates `𝔸_ℚ ⊗_ℚ A` it is `x ↦ σ(x)⁻¹` for the scalar
extension `σ` of the rational involution. -/
def divisionRationalAdelicTwist : AdelicGroupPoints ℚ GQ →* AdelicGroupPoints ℚ GQ :=
  (rcoord).symm.toMonoidHom.comp ((sQ).inverseUnits.toMonoidHom.comp (rcoord).toMonoidHom)

theorem rcoord_divisionRationalAdelicTwist (y : AdelicGroupPoints ℚ GQ) :
    rcoord (divisionRationalAdelicTwist D y) = (sQ).inverseUnits (rcoord y) :=
  (rcoord).apply_symm_apply _

/-- The twist of `G_ℚ(𝔸_ℚ)` is continuous. -/
theorem continuous_divisionRationalAdelicTwist :
    Continuous (divisionRationalAdelicTwist D) := by
  have : FiniteDimensional ℚ A := Module.Finite.trans F A
  let _ : IsTopologicalRing (Adeles ℚ ⊗[ℚ] A) := IsModuleTopology.isTopologicalRing (Adeles ℚ) _
  let e : AdelicGroupPoints ℚ GQ ≃ₜ* (Adeles ℚ ⊗[ℚ] A)ˣ :=
    FiniteAlgebraUnits.affinePointsContinuousEquiv D.rationalBasis (R := Adeles ℚ)
  have hτ : Continuous (sQ : Adeles ℚ ⊗[ℚ] A → Adeles ℚ ⊗[ℚ] A) :=
    IsModuleTopology.continuous_of_linearMap (sQ).linear
  have hinv : Continuous ((sQ).inverseUnits : (Adeles ℚ ⊗[ℚ] A)ˣ → (Adeles ℚ ⊗[ℚ] A)ˣ) := by
    apply Units.continuous_iff.mpr
    refine ⟨?_, ?_⟩
    · change Continuous (fun u : (Adeles ℚ ⊗[ℚ] A)ˣ =>
        sQ ((u⁻¹ : (Adeles ℚ ⊗[ℚ] A)ˣ) : Adeles ℚ ⊗[ℚ] A))
      exact hτ.comp (Units.continuous_val.comp continuous_inv)
    · change Continuous (fun u : (Adeles ℚ ⊗[ℚ] A)ˣ =>
        sQ ((u⁻¹⁻¹ : (Adeles ℚ ⊗[ℚ] A)ˣ) : Adeles ℚ ⊗[ℚ] A))
      simp only [inv_inv]
      exact hτ.comp Units.continuous_val
  exact e.symm.continuous.comp (hinv.comp e.continuous)

/-- The rational comparison of coordinates carries the rational twist to the twist over `E`. -/
theorem divisionRationalAdelicUnits_inverseUnits (t : (Adeles ℚ ⊗[ℚ] A)ˣ) :
    divisionRationalAdelicUnits (F := F) ((sQ).inverseUnits t) =
      (s).inverseUnits (divisionRationalAdelicUnits (F := F) t) := by
  apply Units.ext
  rw [divisionRationalAdelicUnits_val]
  change rationalTensorAdelesEquiv E A (sQ ((t⁻¹ : (Adeles ℚ ⊗[ℚ] A)ˣ) : Adeles ℚ ⊗[ℚ] A)) =
    s (((divisionRationalAdelicUnits (F := F) t)⁻¹ : (Adeles E ⊗[E] A)ˣ) : Adeles E ⊗[E] A)
  rw [rationalTensorAdelesEquiv_baseChange, ← map_inv, divisionRationalAdelicUnits_val]

/-- **The comparison intertwines the twists.** The image of the twist of a point of `G_d(𝔸_F)`
is the rational twist of its image. -/
theorem divisionRationalAdelicEquiv_involution (x : AdelicGroupPoints F Gd) :
    divisionRationalAdelicEquiv D (divisionAdelicInvolution D x) =
      divisionRationalAdelicTwist D (divisionRationalAdelicEquiv D x) := by
  apply (rcoord).injective
  apply (divisionRationalAdelicUnits (E := E) (F := F)).injective
  rw [divisionRationalAdelicUnits_rcoord, rcoord_divisionRationalAdelicTwist,
    divisionRationalAdelicUnits_inverseUnits, divisionRationalAdelicUnits_rcoord,
    divisionAdelicTensorUnitsEquiv_involution]

/-- The local twist of `G_ℚ(ℚ_v)` at a place `v` of `ℚ`: in the coordinates `ℚ_v ⊗_ℚ A` it is
`x ↦ σ(x)⁻¹` for the scalar extension `σ` of the rational involution. -/
def divisionRationalLocalTwist (v : Place ℚ) :
    PlaceGroupPoints ℚ GQ v →* PlaceGroupPoints ℚ GQ v :=
  (FiniteAlgebraUnits.affinePointsEquiv D.rationalBasis (placeCompletion ℚ v)).symm.toMonoidHom.comp
    ((D.rationalInvolution.baseChange (placeCompletion ℚ v)).inverseUnits.toMonoidHom.comp
      (FiniteAlgebraUnits.affinePointsEquiv D.rationalBasis (placeCompletion ℚ v)).toMonoidHom)

theorem affinePointsEquiv_divisionRationalLocalTwist (v : Place ℚ)
    (y : PlaceGroupPoints ℚ GQ v) :
    FiniteAlgebraUnits.affinePointsEquiv D.rationalBasis (placeCompletion ℚ v)
        (divisionRationalLocalTwist D v y) =
      (D.rationalInvolution.baseChange (placeCompletion ℚ v)).inverseUnits
        (FiniteAlgebraUnits.affinePointsEquiv D.rationalBasis (placeCompletion ℚ v) y) :=
  MulEquiv.apply_symm_apply _ _

/-- The local twist is continuous. -/
theorem continuous_divisionRationalLocalTwist (v : Place ℚ) :
    Continuous (divisionRationalLocalTwist D v) := by
  have : FiniteDimensional ℚ A := Module.Finite.trans F A
  let _ : IsTopologicalRing (placeCompletion ℚ v ⊗[ℚ] A) :=
    IsModuleTopology.isTopologicalRing (placeCompletion ℚ v) _
  let e : PlaceGroupPoints ℚ GQ v ≃ₜ* (placeCompletion ℚ v ⊗[ℚ] A)ˣ :=
    FiniteAlgebraUnits.affinePointsContinuousEquiv D.rationalBasis (R := placeCompletion ℚ v)
  let τ := D.rationalInvolution.baseChange (placeCompletion ℚ v)
  have hτ : Continuous (τ : placeCompletion ℚ v ⊗[ℚ] A → placeCompletion ℚ v ⊗[ℚ] A) :=
    IsModuleTopology.continuous_of_linearMap τ.linear
  have hinv : Continuous (τ.inverseUnits : (placeCompletion ℚ v ⊗[ℚ] A)ˣ →
      (placeCompletion ℚ v ⊗[ℚ] A)ˣ) := by
    apply Units.continuous_iff.mpr
    refine ⟨?_, ?_⟩
    · change Continuous (fun u : (placeCompletion ℚ v ⊗[ℚ] A)ˣ =>
        τ ((u⁻¹ : (placeCompletion ℚ v ⊗[ℚ] A)ˣ) : placeCompletion ℚ v ⊗[ℚ] A))
      exact hτ.comp (Units.continuous_val.comp continuous_inv)
    · change Continuous (fun u : (placeCompletion ℚ v ⊗[ℚ] A)ˣ =>
        τ ((u⁻¹⁻¹ : (placeCompletion ℚ v ⊗[ℚ] A)ˣ) : placeCompletion ℚ v ⊗[ℚ] A))
      simp only [inv_inv]
      exact hτ.comp Units.continuous_val
  exact e.symm.continuous.comp (hinv.comp e.continuous)

/-- The coordinates of the component at `v` of a point of `G_ℚ(𝔸_ℚ)` are the image of its adelic
coordinates under the projection `𝔸_ℚ → ℚ_v`. -/
theorem affinePointsEquiv_atPlace (v : Place ℚ) (y : AdelicGroupPoints ℚ GQ) :
    FiniteAlgebraUnits.affinePointsEquiv D.rationalBasis (placeCompletion ℚ v)
        (atPlace ℚ GQ v y) =
      Units.map (AlgebraInvolution.changeCoefficients (A := A)
        (adeleProjection ℚ v)).toMonoidHom (rcoord y) :=
  FiniteAlgebraUnits.affinePointsEquiv_naturality D.rationalBasis
    (CommAlgCat.ofHom (adeleProjection ℚ v)) y

/-- **The rational twist acts place by place.** The component at `v` of the twist of a point of
`G_ℚ(𝔸_ℚ)` is the local twist of its component at `v`. -/
theorem atPlace_divisionRationalAdelicTwist (v : Place ℚ) (y : AdelicGroupPoints ℚ GQ) :
    atPlace ℚ GQ v (divisionRationalAdelicTwist D y) =
      divisionRationalLocalTwist D v (atPlace ℚ GQ v y) := by
  apply (FiniteAlgebraUnits.affinePointsEquiv D.rationalBasis (placeCompletion ℚ v)).injective
  rw [affinePointsEquiv_divisionRationalLocalTwist, affinePointsEquiv_atPlace,
    affinePointsEquiv_atPlace, rcoord_divisionRationalAdelicTwist]
  apply Units.ext
  change AlgebraInvolution.changeCoefficients (A := A) (adeleProjection ℚ v)
      (sQ (((rcoord y)⁻¹ : (Adeles ℚ ⊗[ℚ] A)ˣ) : Adeles ℚ ⊗[ℚ] A)) =
    D.rationalInvolution.baseChange (placeCompletion ℚ v)
      (((Units.map (AlgebraInvolution.changeCoefficients (A := A)
        (adeleProjection ℚ v)).toMonoidHom (rcoord y))⁻¹ :
          (placeCompletion ℚ v ⊗[ℚ] A)ˣ) : placeCompletion ℚ v ⊗[ℚ] A)
  rw [AlgebraInvolution.changeCoefficients_involution, Units.coe_map_inv]
  rfl

end RationalPlaces

end Langlands.Shimura.HarrisClozel
