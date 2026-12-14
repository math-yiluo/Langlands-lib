import Langlands.BaseChange.Unitary.SimilitudeLeviProductCoefficientValuation
import Langlands.LocalField.UnramifiedTower

/-! # Presentations of the multiplier algebra and its coefficient fields -/

set_option autoImplicit false
noncomputable section

open Topology
universe r s u v a b

namespace Langlands.BaseChange.Unitary

open LocalField

/-- A topological product presentation of the multiplier algebra over the ground field. -/
structure MultiplierPresentation (F : Type r) [Field F] [CharZero F] [TopologicalSpace F]
    [ValuativeRel F] [IsNonarchimedeanLocalField F] (S : Type s) [CommRing S] [TopologicalSpace S] where
  P : UnramifiedEtaleCoordinates.{a,b} F
  equiv : P.L ≃+* S
  homeo : IsHomeomorph equiv

namespace MultiplierPresentation

variable {F : Type r} [Field F] [CharZero F] [TopologicalSpace F]
  [ValuativeRel F] [IsNonarchimedeanLocalField F]
  {S : Type s} [CommRing S] [TopologicalSpace S] {n : ℕ}

/-- The ground field is a product indexed by a singleton. -/
def ground (F : Type r) [Field F] [CharZero F] [TopologicalSpace F]
    [ValuativeRel F] [IsNonarchimedeanLocalField F] : MultiplierPresentation.{r,r,0,r} F F := by
  let P : UnramifiedEtaleCoordinates.{0,r} F :=
    { I := Unit, B := fun _ => F, localData := fun _ => LocalFieldData.ofInstances F
      unramified := fun _ _ => rfl }
  let e := RingEquiv.piUnique (fun _ : Unit => F)
  have he : Continuous e := continuous_apply default
  have hi : Continuous e.symm := continuous_pi fun _ => continuous_id
  exact ⟨P,e, (show (P.L ≃ₜ F) from ⟨e.toEquiv,he,hi⟩).isHomeomorph⟩

/-- The upper algebra already has product coordinates. -/
def upper (P : UnramifiedEtaleCoordinates.{a,b} F) : MultiplierPresentation.{r,max a b,a,b} F P.L :=
  ⟨P, RingEquiv.refl _, (Homeomorph.refl P.L).isHomeomorph⟩

variable (D : MultiplierPresentation.{r,s,a,b} F S) (C : SimilitudeModel.{u,v} S n)

/-- Express scalars in the product coordinates, retaining the same matrices. -/
abbrev model : SimilitudeModel.{u,v} D.P.L n where
  unitary := C.unitary
  scalar := C.scalar.comp D.equiv.toRingHom
  scalar_closedEmbedding := C.scalar_closedEmbedding.comp D.homeo.isClosedEmbedding
  fixedCoefficients x := by
    rw [C.fixedCoefficients]
    exact iff_of_eq (congrArg (x ∈ ·) (D.equiv.surjective.range_comp C.scalar).symm)
  standardForm := C.standardForm

def baseMap (i : D.P.I) : UnramifiedMap F (D.P.B i) :=
  ⟨algebraMap F (D.P.B i), D.P.unramified i⟩

def coefficientMap (w : C.unitary.W) : UnramifiedMap F (C.unitary.B w) where
  hom := ((D.model C).scalarAt w).comp (algebraMap F D.P.L)
  valuation_eq x := by
    by_cases hw : C.unitary.bar w = w
    · exact (D.model C).discreteValuation_scalar_algebraMap w hw x
    · exact (D.model C).discreteValuation_scalar_algebraMap_of_exchanged w hw x

variable [DecidableEq D.P.I]

/-- The coefficient indices over the given multiplier factor. -/
abbrev Fibre (i : D.P.I) := {w : C.unitary.W // C.scalar (D.equiv (Pi.single i 1)) w = 1}

variable {D C}

namespace Fibre

variable {i : D.P.I} (w : D.Fibre C i)

/-- The field map from the multiplier factor to this coefficient. -/
def embedding : UnramifiedMap (D.P.B i) (C.unitary.B w.val) :=
  UnramifiedMap.ofTriangle (D.baseMap i) (D.coefficientMap C w.val)
    ((D.model C).scalarFactor w.val i w.property)
    ((continuous_apply w.val).comp ((C.scalar_closedEmbedding.continuous.comp D.homeo.continuous).comp
      (continuous_single i)))
    (fun x => ((D.model C).scalarAt_eq_scalarFactor w.val i w.property (algebraMap F D.P.L x)).symm)

theorem scalar (x : D.P.L) : C.scalar (D.equiv x) w.val = w.embedding.hom (x i) :=
  (D.model C).scalarAt_eq_scalarFactor w.val i w.property x

end Fibre
end MultiplierPresentation
end Langlands.BaseChange.Unitary
