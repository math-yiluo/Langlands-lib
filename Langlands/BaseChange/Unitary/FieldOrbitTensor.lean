import Langlands.BaseChange.Unitary.UnramifiedFieldOrbit
import Langlands.LocalField.UnramifiedTower

/-! # Tensor coordinates on the generic fibre of an unramified field orbit -/

set_option autoImplicit false
noncomputable section

open ValuativeRel Topology
open scoped TensorProduct
universe u

namespace Langlands.BaseChange.Unitary.UnramifiedFieldOrbit

variable {K : Type u} [Field K] [TopologicalSpace K] [ValuativeRel K]
  [IsNonarchimedeanLocalField K] (D : UnramifiedFieldOrbit K)

abbrev Scalars := D.R ⊗[𝒪[K]] K
abbrev Entries (w : D.W) := D.Scalars ⊗[D.R] D.B w

/-- Evaluation of a tensor multiplier in the multiplier field. -/
def evalScalar : D.Scalars ≃+* D.L := D.base.genericEquiv

/-- Evaluation of a tensor entry in its original coefficient field. -/
def evalEntry (w : D.W) : D.Entries w ≃+* D.E w := D.base.towerEquiv (D.scalar w)

@[simp] theorem evalScalar_tmul (r : D.R) (k : K) :
    D.evalScalar (r ⊗ₜ[𝒪[K]] k) = D.base.hom k * (r : D.L) := D.base.genericEquiv_tmul r k

@[simp] theorem evalEntry_tmul (w : D.W) (s : D.Scalars) (b : D.B w) :
    D.evalEntry w (s ⊗ₜ[D.R] b) = (D.scalar w).hom (D.evalScalar s) * (b : D.E w) :=
  D.base.towerEquiv_tmul (D.scalar w) s b

@[simp] theorem evalEntry_scalar (w : D.W) (s : D.Scalars) :
    D.evalEntry w (s ⊗ₜ[D.R] (1 : D.B w)) = (D.scalar w).hom (D.evalScalar s) := by
  rw [evalEntry_tmul, show ((1 : D.B w) : D.E w) = 1 from rfl, mul_one]

@[simp] theorem evalEntry_conj (w : D.W) (z : D.Entries (D.bar w)) :
    D.evalEntry w (baseChangePartnerConj D.bar D.integerConj D.Scalars w z) =
      (D.c w).hom (D.evalEntry (D.bar w) z) := by
  induction z using TensorProduct.inductionOn with
  | tmul s b =>
    rw [baseChangePartnerConj, Algebra.TensorProduct.map_tmul, AlgHom.id_apply,
      evalEntry_tmul, evalEntry_tmul, map_mul, D.commutes]
    rfl
  | add z t hz ht => simp only [map_add, hz, ht]

theorem entry_integral (w : D.W) (z : D.Entries w) :
    (∃ t : D.B w, (1 : D.Scalars) ⊗ₜ[D.R] t = z) ↔ D.evalEntry w z ∈ 𝒪[D.E w] := by
  constructor
  · rintro ⟨t,rfl⟩
    rw [evalEntry_tmul, map_one, map_one, one_mul]
    exact t.property
  · intro h
    refine ⟨⟨_,h⟩,(D.evalEntry w).injective ?_⟩
    rw [evalEntry_tmul, map_one, map_one, one_mul]

theorem scalar_integral (z : D.Scalarsˣ) :
    (∃ r : D.Rˣ, algebraMap D.R D.Scalars r.val = z.val) ↔
    D.evalScalar z.val ∈ 𝒪[D.L] ∧ D.evalScalar (z⁻¹ : D.Scalarsˣ).val ∈ 𝒪[D.L] := by
  have he (r : D.R) : D.evalScalar (algebraMap D.R D.Scalars r) = r :=
    D.base.genericAlgEquiv.commutes r
  constructor
  · rintro ⟨r,hr⟩
    have hz : Units.map (algebraMap D.R D.Scalars).toMonoidHom r = z := Units.ext hr
    subst z
    rw [← map_inv]
    exact ⟨(he r.val).symm ▸ r.val.property, (he r.inv).symm ▸ r.inv.property⟩
  · rintro ⟨h,h'⟩
    let r : D.Rˣ := ⟨⟨_,h⟩,⟨_,h'⟩,Subtype.ext (by
      change D.evalScalar z.val * D.evalScalar z.inv = 1
      rw [← map_mul,z.val_inv,map_one]),Subtype.ext (by
      change D.evalScalar z.inv * D.evalScalar z.val = 1
      rw [← map_mul,z.inv_val,map_one])⟩
    exact ⟨r,D.evalScalar.injective (he r.val)⟩

/-- Pull back the topology of the multiplier field to the test algebra. -/
@[instance_reducible] def scalarTopology : TopologicalSpace D.Scalars := TopologicalSpace.induced D.evalScalar inferInstance

attribute [local instance] scalarTopology

theorem continuous_evalScalar : Continuous D.evalScalar := continuous_induced_dom

theorem topologicalRing_scalars : IsTopologicalRing D.Scalars :=
  { isTopologicalAddGroup_induced D.evalScalar, continuousMul_induced D.evalScalar with }

theorem continuous_tmul (r : D.R) : Continuous (fun k : K => r ⊗ₜ[𝒪[K]] k) := by
  apply (show IsInducing D.evalScalar from ⟨rfl⟩).continuous_iff.mpr
  simpa only [Function.comp_def, evalScalar_tmul] using D.base.continuous.mul_const (r : D.L)

theorem continuous_evalEntry (w : D.W) :
    let _ := moduleTopology D.Scalars (D.Entries w)
    Continuous (D.evalEntry w) := by
  let _ := D.topologicalRing_scalars
  let _ := moduleTopology D.Scalars (D.Entries w)
  let f := (D.scalar w).hom.comp D.evalScalar.toRingHom
  let _ := f.toAlgebra
  let _ : ContinuousSMul D.Scalars (D.E w) := continuousSMul_of_algebraMap _ _
    ((D.scalar w).continuous.comp D.continuous_evalScalar)
  let e : D.Entries w ≃ₐ[D.Scalars] D.E w :=
    { D.evalEntry w with commutes' := D.evalEntry_scalar w }
  exact IsModuleTopology.continuous_of_linearMap e.toLinearMap

end Langlands.BaseChange.Unitary.UnramifiedFieldOrbit
