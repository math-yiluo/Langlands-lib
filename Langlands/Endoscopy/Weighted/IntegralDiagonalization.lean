import Langlands.Endoscopy.Weighted.GeometricIntegralPoint

/-! # Geometric integral diagonalization at unit Levi discriminant -/

noncomputable section
namespace Langlands.Endoscopy.Weighted
open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Nonstandard GeometricLie
open GroupScheme.GaloisPointComparison LocalField
open scoped ValuativeRel CategoryTheory.MonObj GroupScheme.Lie.FieldLie RationalLie GeometricLie

universe u v
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 190000
set_option maxRecDepth 14000

variable {F E : Type u} [Field F] [Field E] {G : GroupScheme (Spec (CommRingCat.of F))}
local notation "Ω" => SeparableClosure F

variable [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {Γ : Type v} [Group Γ] [Finite Γ] {D : BasedDatum}
    {π : UnramifiedQuotient F Γ} {ρ : Γ →* D.datum.Aut} {S : Set D.I}
    {C : LocalLevi π ρ S}

namespace LocalLevi

open Facet LocalGalois LocalGalois.Separable
attribute [local instance] affineBaseChange splitNormedField splitUltrametric splitComplete
  splitHasExtension splitIntegerAlgebra splitScalarTower
local notation "O" => extensionIntegers F (SeparableClosure F)

/-- An integral geometric point preserves the geometric Lie lattice. -/
theorem integralPoint_mem_latticeFixer (C : LocalLevi π ρ S) {g : Points Ω C.G}
    (hg : GeometricLie.IntegralPoint C.B g) : g ∈ latticeFixer C.B := by
  obtain ⟨k, hk, rfl⟩ := hg
  intro X
  obtain ⟨Y, rfl⟩ := (Lie.kernelBaseChangeLinearEquiv F Ω C.G Ω).surjective X
  have hm := Facet.LocalLevi.adjoint_mem_geometricLattice_iff C O integers_iff hk Y
  rw [Lie.kernelBaseChangeLinearEquiv_adjoint] at hm
  exact hm

/-- A geometric diagonalization preserving the ambient Lie lattice. -/
def IntegralDiagonalizes (C : LocalLevi π ρ S) (x : RationalLie.Space C.M)
    (Z : ToralPoint D Ω) (m : Points Ω C.M) : Prop :=
  C.Diagonalizes x Z m ∧ (m ≫ C.i.hom.hom) ∈ latticeFixer C.B

variable {x : RationalLie.Space C.M} {Z : ToralPoint D (SeparableClosure F)}
    {m : Points (SeparableClosure F) C.M}

/-- Improve a geometric diagonalization of an integral vector with unit
Levi discriminant. -/
theorem Diagonalizes.integral (h : C.Diagonalizes x Z m) (hC : C.Integral) (hr : ToralRegular Z)
    (hx : Lie.targetMapLinear C.i F x ∈ RationalLie.lattice C.B)
    (hu : FML.ord F (lieDiscriminant F x) = 0) : ∃ n, C.IntegralDiagonalizes x Z n := by
  obtain ⟨E, hf, hs, g, rfl⟩ := exists_splitting_point m C.P.isTorus_torus
  let := FiniteExtension.normedField F E
  let := FiniteExtension.valuativeRel F E
  let := FiniteExtension.isLocalField F E
  let : ValuativeExtension F E := ⟨FiniteExtension.algebraMap_vle_iff F E⟩
  let : (ValuativeRel.valuation F).HasExtension (ValuativeRel.valuation E) := by
    constructor
    intro a b
    change ValuativeRel.valuation F a ≤ ValuativeRel.valuation F b ↔
      ValuativeRel.valuation E (algebraMap F E a) ≤ ValuativeRel.valuation E (algebraMap F E b)
    simp only [← Valuation.Compatible.vle_iff_le, ValuativeExtension.vle_iff_vle]
  obtain ⟨A⟩ := C.exists_toralModel hC
  obtain ⟨k, hk, he⟩ := A.improve hx hu g hs (h.centralizer hr)
  refine ⟨towerPoint Ω C.M k, ?_, ?_⟩
  · obtain ⟨ξ, ht, hd⟩ := h
    refine ⟨ξ, ht, ?_⟩
    change towerPoint Ω C.M k • (extend Ω C.M x).val = _
    rw [← towerPoint_smul, he, towerPoint_smul]
    exact hd
  · rw [← towerPoint_map]
    exact C.integralPoint_mem_latticeFixer (towerPoint_integral C.B _ hk)

end LocalLevi
end Langlands.Endoscopy.Weighted
