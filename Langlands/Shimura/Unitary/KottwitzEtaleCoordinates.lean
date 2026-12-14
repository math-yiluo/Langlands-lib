import Langlands.Shimura.Unitary.KottwitzFactorFields
import Langlands.BaseChange.Unitary.SimilitudeRegularClassDescription.AdjointFactors
import Langlands.Shimura.Unitary.FiniteModels

/-! # Field factors and involution of the extended coefficient algebra -/
noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 6000

open NumberField Langlands.BaseChange.Unitary Langlands.Global Langlands.Global.AdelicFunctoriality
open scoped WithZero

namespace Langlands.Shimura.KottwitzLocal.ChartFactors
open SimilitudeModel.RegularFieldFactors FiniteUnitary

universe u
variable {p : ℕ} [Fact p.Prime] (S : Type u) [CommRing S] [IsArtinianRing S] [IsReduced S]

/-- Use the universe of the algebra for the labels as well as for the fields. -/
abbrev Index := ULift.{u} (Fin (ofArtinian S).count)

abbrev FieldAt (i : Index S) := (ofArtinian S).fieldAt i.down

def coordinates : S ≃+* ∀ i : Index S, FieldAt S i :=
  (ofArtinian S).coordinates.trans (RingEquiv.piCongrLeft (ofArtinian S).fieldAt Equiv.ulift).symm

theorem coordinates_apply (x : S) (i : Index S) :
    coordinates S x i = Ideal.Quotient.mk (maximalEnum S i.down).asIdeal x := rfl

theorem index_nonempty [Nontrivial S] : Nonempty (Index S) := by
  obtain ⟨m⟩ : Nonempty (MaximalSpectrum S) := inferInstance
  exact ⟨⟨(maximalEnum S).symm m⟩⟩

variable [Algebra (BaseField p) S] [Module.Finite (BaseField p) S]

local instance : CharZero (BaseField p) := Algebra.charZero_of_charZero ℚ _

abbrev data (p : ℕ) [Fact p.Prime] (S : Type u) [CommRing S] [IsArtinianRing S]
    [IsReduced S] [Algebra (BaseField p) S] [Module.Finite (BaseField p) S] (i : Index S) :
    LocalFieldData (FieldAt S i) := chartFactorData p (FieldAt S i)

variable {S}

theorem valuation_prime (hS : InertiaFixed p S) (i : Index S) :
    (data p S i).discreteValuation (p : FieldAt S i) = WithZero.exp (-1) := by
  apply InertiaFixed.valuation_prime (p := p)
  exact hS.of_surjective (Ideal.Quotient.mkₐ (BaseField p) (maximalEnum S i.down).asIdeal)
    Ideal.Quotient.mk_surjective

section Scalar
variable {F : Type*} [Field F] [CharZero F] [TopologicalSpace F] [ValuativeRel F]
    [IsNonarchimedeanLocalField F] [Algebra (BaseField p) F] [IsModuleTopology (BaseField p) F]
    [Algebra F S] [Module.Finite F S] [IsScalarTower (BaseField p) F S] [Nontrivial S]

/-- Scalar factors as unramified coordinates over the intermediate completion. -/
abbrev scalar (F : Type*) [Field F] [CharZero F] [TopologicalSpace F] [ValuativeRel F]
    [IsNonarchimedeanLocalField F] [Algebra (BaseField p) F] [IsModuleTopology (BaseField p) F]
    [Algebra F S] [Module.Finite F S] [IsScalarTower (BaseField p) F S]
    (hS : InertiaFixed p S) : UnramifiedEtaleCoordinates.{u,u} F where
  I := Index S
  nonempty := index_nonempty S
  B := FieldAt S
  algebra i := inferInstanceAs (Algebra F (S ⧸ (maximalEnum S i.down).asIdeal))
  finiteOver i := inferInstanceAs (Module.Finite F (S ⧸ (maximalEnum S i.down).asIdeal))
  localData := data p S
  unramified i x := by
    let := (data p S i).topology
    let := (data p S i).valuativeRel
    let := (data p S i).localField
    let := chartFactorData_module p (FieldAt S i)
    refine valuation_map_of_uniformizer (algebraMap F (FieldAt S i)) ?_ (p : F) ?_ x
    · exact IsModuleTopology.continuous_of_linearMap
        (IsScalarTower.toAlgHom (BaseField p) F (FieldAt S i)).toLinearMap
    rw [map_natCast]
    exact valuation_prime hS i

/-- The scalar factorization respects the intermediate coefficient field. -/
def scalarEquiv (F : Type*) [Field F] [CharZero F] [TopologicalSpace F] [ValuativeRel F]
    [IsNonarchimedeanLocalField F] [Algebra (BaseField p) F] [IsModuleTopology (BaseField p) F]
    [Algebra F S] [Module.Finite F S] [IsScalarTower (BaseField p) F S] (hS : InertiaFixed p S) : S ≃ₐ[F] (scalar F hS).L where
  toRingEquiv := coordinates S
  commutes' _ := rfl

end Scalar

section Conjugation
variable (σ : S ≃ₐ[BaseField p] S)

abbrev bar (i : Index S) : Index S := ⟨factorIndex σ.toRingEquiv i.down⟩

def conjugate (i : Index S) : FieldAt S (bar σ i) ≃ₐ[BaseField p] FieldAt S i where
  toRingEquiv := (factorAction σ.toRingEquiv).transport i.down
  commutes' x := by
    exact congrArg (Ideal.Quotient.mk (maximalEnum S i.down).asIdeal) (σ.commutes x)

variable (hσ : ∀ x, σ (σ x) = x)

omit [Module.Finite (BaseField p) S] in
include hσ in
theorem bar_involutive : Function.Involutive (bar σ) := fun i =>
  congrArg ULift.up (factorIndex_involutive σ.toRingEquiv hσ i.down)

omit [Module.Finite (BaseField p) S] in
include hσ in
theorem conjugate_involutive (x : ∀ i, FieldAt S i) (i : Index S) :
    conjugate σ i (conjugate σ (bar σ i) (x (bar σ (bar σ i)))) = x i := by
  obtain ⟨a,rfl⟩ := (coordinates S).surjective x
  exact congrArg (fun y => coordinates S y i) (hσ a)

variable {n : ℕ} (U : UnramifiedUnitaryDatum n) (φ : U.Coefficients →+* S)
  (hφ : ∀ x, σ (φ x) = φ (U.coefficientConjugation x))

include hσ hφ in
theorem fixed_quadratic (hS : InertiaFixed p S) (i : Index S) (h : bar σ i = i) :
    IsUnramifiedQuadratic (data p S i)
      ((RingEquiv.cast (R := FieldAt S) h.symm).trans (conjugate σ i).toRingEquiv) := by
  have h' : (factorAction σ.toRingEquiv).index i.down = i.down := congrArg ULift.down h
  have he : RingEquiv.cast (R := FieldAt S) h.symm =
      RingEquiv.cast (R := (ofArtinian S).fieldAt) h'.symm := by
    suffices ∀ (i j : Index S) (a : i = j), RingEquiv.cast (R := FieldAt S) a =
        RingEquiv.cast (R := (ofArtinian S).fieldAt) (congrArg ULift.down a) by exact this _ _ h.symm
    rintro i _ rfl
    rfl
  rw [he]
  have : CharZero ((ofArtinian S).fieldAt i.down) := Algebra.charZero_of_charZero (BaseField p) _
  constructor
  · have hP : ((maximalEnum S i.down).asIdeal).comap σ.toRingEquiv = (maximalEnum S i.down).asIdeal := by
      rw [← maximalEnum_factorIndex]
      exact congrArg (fun j => (maximalEnum S j).asIdeal) h'
    exact (fixedFactor_quadratic σ.toRingEquiv hσ i.down h'
      (U.exists_sub_not_mem_of_coefficients φ σ.toRingEquiv hφ _ hP)).1
  · exact ⟨⟨p, map_natCast _ _⟩, valuation_prime hS i⟩

/-- A standard antidiagonal unitary datum on the factors of an algebra with involution. -/
abbrev unitary (hS : InertiaFixed p S) (σ : S ≃ₐ[BaseField p] S) (hσ : ∀ x, σ (σ x) = x)
    (U : UnramifiedUnitaryDatum n) (φ : U.Coefficients →+* S)
    (hφ : ∀ x, σ (φ x) = φ (U.coefficientConjugation x)) : UnramifiedUnitaryDatum.{u,u} n where
  W := Index S
  bar := bar σ
  bar_involutive := bar_involutive σ hσ
  B := FieldAt S
  charZero i := Algebra.charZero_of_charZero (BaseField p) _
  localData := data p S
  c i := (conjugate σ i).toRingEquiv
  continuous_c i := by
    let (j : Index S) := (data p S j).topology
    let (j : Index S) := (data p S j).valuativeRel
    let (j : Index S) := (data p S j).localField
    let (j : Index S) := chartFactorData_module p (FieldAt S j)
    exact IsModuleTopology.continuous_of_linearMap (conjugate σ i).toLinearMap
  continuous_c_symm i := by
    let (j : Index S) := (data p S j).topology
    let (j : Index S) := (data p S j).valuativeRel
    let (j : Index S) := (data p S j).localField
    let (j : Index S) := chartFactorData_module p (FieldAt S j)
    exact IsModuleTopology.continuous_of_linearMap (conjugate σ i).symm.toLinearMap
  c_involutive := conjugate_involutive σ hσ
  unramified := fixed_quadratic σ hσ U φ hφ hS
  J i := maxWittUnit (C := (data p S i).Integers) n
  J_hermitian w i j := by
    change (conjugate σ w).toRingEquiv
      ((if j.rev = i then 1 else 0 : (data p S (bar σ w)).Integers) : FieldAt S (bar σ w)) =
      ((if i.rev = j then 1 else 0 : (data p S w).Integers) : FieldAt S w)
    have h : j.rev = i ↔ i.rev = j := by
      constructor <;> intro h <;> simpa using (congrArg Fin.rev h).symm
    simp only [h]
    split_ifs <;> simp

include hσ hφ in
theorem unitary_conjugation (hS : InertiaFixed p S) (x : S) :
    (unitary hS σ hσ U φ hφ).coefficientConjugation (coordinates S x) = coordinates S (σ x) := rfl

end Conjugation
end Langlands.Shimura.KottwitzLocal.ChartFactors
