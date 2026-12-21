import Langlands.Endoscopy.Data.StandardOutKernel.CompactCentralizer
import Langlands.Representation.RealReductive.EulerPoincareOrbitalReductionProof
import Mathlib.LinearAlgebra.UnitaryGroup

/-! # Connectedness of the unitary part of the dual group -/

open Langlands.Endoscopy.Parameter Langlands.Endoscopy.Generic Langlands.RealReductive

namespace Langlands.Endoscopy.Data

universe u
variable {W : Type u} [Group W]

/-- The dual group of a reductive matrix model is open in its real polynomial
 envelope inside the complex general linear group. -/
private lemma dual_open_envelope (L : MatrixLGroup W) (hL : L.IsReductiveModel) :
    IsOpen (L.dual.subgroupOf ((glComplex L.n).polynomialEnvelope L.dual) :
      Set ((glComplex L.n).polynomialEnvelope L.dual)) := by
  obtain ⟨R, hR⟩ := hL.exists_realReductiveGroup
  have hr : R.toUnits.range = L.dual := by
    rw [hR]
    exact L.dual.subtype_range
  have hle : (glComplex L.n).polynomialEnvelope L.dual ≤ R.hull := by
    intro x hx
    rw [R.mem_hull]
    intro p hp
    apply hx p (R.equations_le hp)
    intro y hy
    have hy' : y ∈ R.hull := R.range_le (hr.symm ▸ hy)
    exact (R.mem_hull y).mp hy' p hp
  have ho := R.isOpen_range
  rw [hr] at ho
  exact ho.preimage (continuous_subtype_val.subtype_mk fun x => hle x.property)

/-- The intersection of the dual group with the unitary group is connected. -/
theorem isConnected_dual_unitary (L : MatrixLGroup W) (hL : L.IsReductiveModel) :
    IsConnected {g : ComplexGL L.n | g ∈ L.dual ∧
      (g : Matrix (Fin L.n) (Fin L.n) ℂ) ∈ Matrix.unitaryGroup (Fin L.n) ℂ} := by
  have hθ : ∀ g ∈ L.dual, (glComplex L.n).cartan g ∈ L.dual := by
    intro g hg
    obtain ⟨h, hh, he⟩ := hL.2 _ (L.dual.inv_mem hg)
    have e : (glComplex L.n).cartan g = h := Units.ext ((glComplex.cartan_val _ _).trans he.symm)
    rwa [e]
  let R := (glComplex L.n).reductiveOfOpenEnvelope L.dual L.dual hθ hθ
    ((glComplex L.n).le_polynomialEnvelope L.dual) (dual_open_envelope L hL)
  have hmem (g : L.dual) : g ∈ R.maximalCompact ↔
      ((g : ComplexGL L.n) : Matrix (Fin L.n) (Fin L.n) ℂ) ∈ Matrix.unitaryGroup (Fin L.n) ℂ := by
    rw [R.mem_maximalCompact_iff_dagger_mul_self, Matrix.mem_unitaryGroup_iff']
    rfl
  have hconn : IsConnected (L.dual : Set (ComplexGL L.n)) := L.connected
  let : ConnectedSpace L.dual := isConnected_iff_connectedSpace.mp hconn
  let : ConnectedSpace R.maximalCompact := R.connectedSpace_maximalCompact
  let f : R.maximalCompact → ComplexGL L.n := fun k => (k.val : ComplexGL L.n)
  have hc : Continuous f := continuous_subtype_val.comp continuous_subtype_val
  have heq : {g : ComplexGL L.n | g ∈ L.dual ∧
      (g : Matrix (Fin L.n) (Fin L.n) ℂ) ∈ Matrix.unitaryGroup (Fin L.n) ℂ} = Set.range f := by
    ext g
    constructor
    · rintro ⟨hg, hu⟩
      exact ⟨⟨⟨g, hg⟩, (hmem _).mpr hu⟩, rfl⟩
    · rintro ⟨k, rfl⟩
      exact ⟨k.val.property, (hmem _).mp k.property⟩
  rw [heq]
  exact isConnected_range hc

end Langlands.Endoscopy.Data
