import Langlands.Endoscopy.Data.SL2TopologicalDual
import Langlands.Endoscopy.Data.TorusElement

/-! # The torus element in the elliptic SL₂ datum -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

namespace Langlands.Endoscopy.Data.SL2EllipticTorus

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Multiplicative
open GroupScheme.TorusPointsTensorGalois LocalDuality Parameter
open scoped _root_.CategoryTheory.MonObj Classical

universe u v t

variable (F E K : Type u) [Field F] [CharZero F] [Field E] [Field K] [Algebra F E]
  [Algebra F K] [FiniteDimensional F E] [IsSepClosure F K]
  (h₂ : Module.finrank F E = 2) (τ : E →ₐ[F] K)
  {W : Type v} [Group W] [TopologicalSpace W] [IsTopologicalGroup W]
  (q : W →ₜ* (K ≃ₐ[F] K)) (hq : DenseRange q)

local notation "T" => WeilGm.normOneCommGroupScheme (CommRingCat.of F) E
local notation "Y" => cocharacterLattice (baseChanged F K T)
local notation "ρ" => torusAction F K T
local notation "κ" => quadraticKappa F E K h₂ τ
local notation "ιτ" => dualEmbedding F E K h₂ τ
local notation "WE" => weilStabilizer τ q
local notation "hWE" => Eq.trans (weilStabilizer_index τ q hq) h₂

/-- The full endoscopic dual group is the image of the norm-one dual torus. -/
def quadraticDualTorus : DualTorusEmbedding (quadraticDatum τ q hq h₂) Y where
  hom := ιτ
  continuous := continuous_dualEmbedding F E K h₂ τ
  injective := dualEmbedding_injective F E K h₂ τ
  le_dual := (dualEmbedding_range_datum F E K h₂ τ WE hWE (weilStabilizer_isOpen τ q)).le
  centralizer_le _ hg _ :=
    (dualEmbedding_range_datum F E K h₂ τ WE hWE (weilStabilizer_isOpen τ q)).ge hg
  s_mem_dual := (dualEmbedding_range_datum F E K h₂ τ WE hWE
    (weilStabilizer_isOpen τ q)).le ⟨(κ).val, dualEmbedding_quadraticKappa F E K h₂ τ⟩

local notation "eτ" => quadraticDualTorus F E K h₂ τ q hq

theorem quadraticDualTorus_sT : (eτ).sT = (κ).val :=
  ((eτ).eq_sT_iff _).mpr (dualEmbedding_quadraticKappa F E K h₂ τ) |>.symm

theorem quadraticDualTorus_sT_independent (υ : E →ₐ[F] K) :
    (eτ).sT = (quadraticDualTorus F E K h₂ υ q hq).sT := by
  rw [quadraticDualTorus_sT, quadraticDualTorus_sT, quadraticKappa_independent F E K h₂ τ υ]

theorem quadraticDualTorus_realizes (w : W) :
    (eτ).Realizes w (ρ (q w)⁻¹).toAddMonoidHom := by
  refine ⟨weylHom WE hWE w, ?_, fun z =>
    dualEmbedding_action F E K h₂ τ WE hWE q.toMonoidHom (mem_weilStabilizer τ q) w z⟩
  change (weylHom WE hWE w, w) ∈ endoscopicGroup WE hWE
  rw [mem_endoscopicGroup]
  simp

private theorem torus_eq_one_of_commute_upper {t : ℂˣ}
    (h : upper 1 * torus t = torus t * upper 1) : t = 1 := by
  have hh := congrArg (fun g : ComplexGL 3 => g.val 0 1) h
  change (upperMatrix 1 * torusMatrix t) 0 1 = (torusMatrix t * upperMatrix 1) 0 1 at hh
  simp [Matrix.mul_apply, Fin.sum_univ_three, torusMatrix, upperMatrix] at hh
  exact hh

theorem quadraticDualTorus_killsCenter (y : Y) : (eτ).KillsCenter y := by
  intro z hz
  have hm : upper 1 ∈ (lgroup W).dual := (mem_lgroup_dual (W := W) _).mpr (upper_mem 1)
  have hc : upper 1 * torus (dualCoordinate F E K h₂ τ z) =
      torus (dualCoordinate F E K h₂ τ z) * upper 1 :=
    Subgroup.mem_centralizer_iff.mp hz.2 (upper 1) hm
  have h : z = 1 := (dualCoordinate F E K h₂ τ).injective
    ((torus_eq_one_of_commute_upper hc).trans (map_one _).symm)
  rw [h]
  rfl

/-- Restriction along an equivariant map into the norm-one cocharacter lattice. -/
def quadraticFixedRestriction {Y' : Type t} [AddCommGroup Y']
    (ρ' : Representation ℤ (K ≃ₐ[F] K) Y') (r : Y' →+ Y)
    (hr : ∀ σ y, r (ρ' σ y) = ρ σ (r y)) : fixedDual ρ' :=
  (eτ).fixedRestriction ρ ρ' r hr (fun y => quadraticDualTorus_killsCenter F E K h₂ τ q hq (r y))
    q.toMonoidHom hq (quadraticDualTorus_realizes F E K h₂ τ q hq) (by
      intro y
      have h (σ : K ≃ₐ[F] K) : (eτ).sT (ofAdd (r (ρ' σ y))) = (κ).val (ofAdd (r y)) := by
        rw [quadraticDualTorus_sT, hr]
        exact (κ).property σ (r y)
      simp_rw [h]
      exact continuous_const)

theorem quadraticFixedRestriction_apply {Y' : Type t} [AddCommGroup Y']
    (ρ' : Representation ℤ (K ≃ₐ[F] K) Y') (r : Y' →+ Y)
    (hr : ∀ σ y, r (ρ' σ y) = ρ σ (r y)) (y : Y') :
    (quadraticFixedRestriction F E K h₂ τ q hq ρ' r hr).val (ofAdd y) =
      (-1 : ℂˣ) ^ quadraticCoordinate F E K h₂ τ (r y) := by
  change (eτ).sT (ofAdd (r y)) = _
  rw [quadraticDualTorus_sT, quadraticKappa_apply]

end Langlands.Endoscopy.Data.SL2EllipticTorus
