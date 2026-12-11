import Langlands.BaseChange.Unitary.SimilitudeRegularClassDescription.AdjointFactors

/-! # The cyclic norm on the field factors of `M_L[γ]`

A ring automorphism of the matrix product algebra that fixes the matrix of a regular
semisimple `γ` preserves its commutant, hence restricts to a ring automorphism of `M[γ]`.
For the base change `γ_L` of a regular semisimple `γ` the generator of the cyclic extension
fixes the matrix of `γ_L`, so it acts on `M_L[γ_L]`. In the residue-field coordinates of
`M_L[γ_L]` the ordered norm of a unit is the product of its translates under this action, and
the same coordinates carry the adjoint norm formulas. -/

noncomputable section

set_option autoImplicit false

open Langlands.Shimura
open scoped BigOperators Matrix IsMulCommutative

namespace Langlands.BaseChange.Unitary

universe u v z w a b r

/-- In a commutative group the ordered norm is the product of the translates. -/
theorem orderedNorm_eq_prod {A : Type*} [CommGroup A] (σ : MulAut A) (d : ℕ) (x : A) :
    orderedNorm σ d x = ∏ i ∈ Finset.range d, (σ ^ i) x := by
  induction d with
  | zero => rfl
  | succ d ih => rw [orderedNorm_succ, ih, Finset.prod_range_succ]

/-- The translates of a unit under the automorphism induced by a ring automorphism. -/
theorem units_mapEquiv_pow_val {A : Type*} [CommRing A] (σ : A ≃+* A) (j : ℕ) (y : Aˣ) :
    (((Units.mapEquiv σ.toMulEquiv) ^ j) y).val = (σ : A → A)^[j] y.val := by
  induction j generalizing y with
  | zero => rfl
  | succ j ih =>
    rw [pow_succ', MulAut.mul_apply, Function.iterate_succ_apply', ← ih y]
    rfl

/-- The ordered norm of a unit of a commutative ring is the product of its translates. -/
theorem orderedNorm_units_val {A : Type*} [CommRing A] (σ : A ≃+* A) (d : ℕ) (x : Aˣ) :
    (orderedNorm (Units.mapEquiv σ.toMulEquiv) d x).val =
      ∏ j ∈ Finset.range d, (σ : A → A)^[j] x.val := by
  rw [orderedNorm_eq_prod, Units.coe_prod]
  exact Finset.prod_congr rfl fun j _ => units_mapEquiv_pow_val σ j x

namespace SimilitudeModel.RegularFieldFactors

variable {A : Type u} [CommRing A] [IsArtinianRing A] [IsReduced A]

/-- In residue-field coordinates the product of the translates is computed factorwise. -/
theorem ofArtinian_symm_prod_iterate (σ : A ≃+* A) (x : A) (d : ℕ) :
    (ofArtinian A).coordinates.symm (fun i => ∏ j ∈ Finset.range d,
        ((factorAction σ).apply^[j] ((ofArtinian A).coordinates x)) i) =
      ∏ j ∈ Finset.range d, (σ : A → A)^[j] x := by
  rw [RingEquiv.symm_apply_eq, map_prod]
  funext i
  rw [Finset.prod_apply]
  exact Finset.prod_congr rfl fun j _ => by rw [factorAction_iterate_coordinates]

end SimilitudeModel.RegularFieldFactors

namespace SimilitudeModel

variable {S : Type r} [CommRing S] [TopologicalSpace S] {n : ℕ}
  (C : SimilitudeModel.{u, v} S n)

theorem ringEquiv_mem_regularAlgebra {γ : C.G} (hγ : C.IsRegularSemisimple γ)
    (f : C.unitary.R ≃+* C.unitary.R) (hf : f (C.matrixUnit γ).val = (C.matrixUnit γ).val)
    (X : C.regularAlgebra γ) :
    C.unitary.matrixCoordinates.symm (f (C.unitary.matrixCoordinates X.val)) ∈
      C.regularAlgebra γ := by
  have hX : C.InRegularAlgebra γ (C.unitary.matrixCoordinates X.val) := by
    change C.unitary.matrixCoordinates.symm (C.unitary.matrixCoordinates X.val) ∈ _
    rw [RingEquiv.symm_apply_apply]
    exact X.2
  apply (C.inRegularAlgebra_iff hγ _).2
  have h := ((C.inRegularAlgebra_iff hγ _).1 hX).map f
  rw [hf] at h
  exact h

/-- A ring automorphism of the matrix product algebra fixing the matrix of `γ`, restricted
to `M[γ]`. -/
def restrictRegular {γ : C.G} (hγ : C.IsRegularSemisimple γ) (f : C.unitary.R ≃+* C.unitary.R)
    (hf : f (C.matrixUnit γ).val = (C.matrixUnit γ).val) :
    C.regularAlgebra γ ≃+* C.regularAlgebra γ where
  toFun X := ⟨_, C.ringEquiv_mem_regularAlgebra hγ f hf X⟩
  invFun X := ⟨_, C.ringEquiv_mem_regularAlgebra hγ f.symm
    (f.symm_apply_eq.2 hf.symm) X⟩
  left_inv X := Subtype.ext (by
    change C.unitary.matrixCoordinates.symm (f.symm (C.unitary.matrixCoordinates
      (C.unitary.matrixCoordinates.symm (f (C.unitary.matrixCoordinates X.val))))) = _
    rw [RingEquiv.apply_symm_apply, RingEquiv.symm_apply_apply, RingEquiv.symm_apply_apply])
  right_inv X := Subtype.ext (by
    change C.unitary.matrixCoordinates.symm (f (C.unitary.matrixCoordinates
      (C.unitary.matrixCoordinates.symm (f.symm (C.unitary.matrixCoordinates X.val))))) = _
    rw [RingEquiv.apply_symm_apply, RingEquiv.apply_symm_apply, RingEquiv.symm_apply_apply])
  map_mul' X Y := Subtype.ext (by
    change C.unitary.matrixCoordinates.symm (f (C.unitary.matrixCoordinates
      (X.val * Y.val))) = C.unitary.matrixCoordinates.symm (f
        (C.unitary.matrixCoordinates X.val)) * C.unitary.matrixCoordinates.symm (f
          (C.unitary.matrixCoordinates Y.val))
    rw [map_mul, map_mul, map_mul])
  map_add' X Y := Subtype.ext (by
    change C.unitary.matrixCoordinates.symm (f (C.unitary.matrixCoordinates
      (X.val + Y.val))) = C.unitary.matrixCoordinates.symm (f
        (C.unitary.matrixCoordinates X.val)) + C.unitary.matrixCoordinates.symm (f
          (C.unitary.matrixCoordinates Y.val))
    rw [map_add, map_add, map_add])

theorem restrictRegular_val {γ : C.G} (hγ : C.IsRegularSemisimple γ)
    (f : C.unitary.R ≃+* C.unitary.R) (hf : f (C.matrixUnit γ).val = (C.matrixUnit γ).val)
    (X : C.regularAlgebra γ) :
    C.unitary.matrixCoordinates (C.restrictRegular hγ f hf X).val =
      f (C.unitary.matrixCoordinates X.val) :=
  RingEquiv.apply_symm_apply _ _

end SimilitudeModel

variable {F : Type r} [Field F] [CharZero F] [TopologicalSpace F] [ValuativeRel F]
  [IsNonarchimedeanLocalField F] {n : ℕ}
  (D : UnramifiedSimilitudeDatum.{u, v, z, w, a, b} F n)

namespace UnramifiedSimilitudeDatum

/-- The generator fixes the matrix of a base-changed element. -/
theorem matrixAction_baseChange (γ : D.base.G) :
    D.matrixAction (D.upper.matrixUnit (D.baseChange γ)).val =
      (D.upper.matrixUnit (D.baseChange γ)).val :=
  congrArg Units.val ((D.ambientAction_fixed _).2 ⟨D.base.matrixUnit γ, rfl⟩)

/-- The cyclic norm formula in the residue-field coordinates of `M_L[γ_L]`. -/
theorem cyclicNormOnRegularFactors_ofArtinian {γ : D.base.G}
    (hγ : D.base.IsRegularSemisimple γ)
    [IsReduced (D.upper.regularAlgebra (D.baseChange γ))] :
    D.CyclicNormOnRegularFactors γ
      (SimilitudeModel.RegularFieldFactors.ofArtinian
        (D.upper.regularAlgebra (D.baseChange γ))) := by
  have hγL := D.regular_baseChange hγ
  let σ := D.upper.restrictRegular hγL D.matrixAction (D.matrixAction_baseChange γ)
  refine ⟨SimilitudeModel.RegularFieldFactors.factorAction σ, ?_, ?_⟩
  · intro x
    rw [SimilitudeModel.RegularFieldFactors.factorAction_symm_apply]
    exact (D.upper.restrictRegular_val hγL D.matrixAction (D.matrixAction_baseChange γ) x).symm
  · intro x
    have hf : ∀ y, Units.map (D.upper.unitary.matrixCoordinates.toMonoidHom.comp
          (D.upper.regularAlgebra (D.baseChange γ)).val.toMonoidHom)
          (Units.mapEquiv σ.toMulEquiv y) =
        D.ambientAction (Units.map (D.upper.unitary.matrixCoordinates.toMonoidHom.comp
          (D.upper.regularAlgebra (D.baseChange γ)).val.toMonoidHom) y) := fun y => Units.ext
      (D.upper.restrictRegular_val hγL D.matrixAction (D.matrixAction_baseChange γ) y.val)
    rw [SimilitudeModel.RegularFieldFactors.ofArtinian_symm_prod_iterate,
      ← orderedNorm_hom _ (Units.mapEquiv σ.toMulEquiv) D.ambientAction hf]
    change D.upper.unitary.matrixCoordinates
        (orderedNorm (Units.mapEquiv σ.toMulEquiv) D.degree x).val.val = _
    exact congrArg D.upper.unitary.matrixCoordinates
      (congrArg Subtype.val (orderedNorm_units_val σ D.degree x))

/-- Clause (d) of the regular class description: one system of field coordinates of
`M_L[γ_L]` carries both the adjoint norm formulas and the cyclic norm formula. -/
theorem exists_upperFieldFactors {γ : D.base.G} (hγ : D.base.IsRegularSemisimple γ) :
    ∃ E, D.upper.AdjointNormsOnFactors (D.baseChange γ) E ∧ D.CyclicNormOnRegularFactors γ E := by
  have hγL := D.regular_baseChange hγ
  have := D.upper.regularAlgebra_isReduced hγL
  exact ⟨_, D.upper.adjointNormsOnFactors_ofArtinian hγL,
    D.cyclicNormOnRegularFactors_ofArtinian hγ⟩

end UnramifiedSimilitudeDatum

end Langlands.BaseChange.Unitary
