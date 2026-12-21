import Langlands.Endoscopy.Data.SL2NormOneDual
import Langlands.Endoscopy.Data.SL2QuadraticDatum
import Langlands.Endoscopy.DualTorus
import Mathlib.Topology.Algebra.ContinuousMonoidHom

/-! # The topological L-group of the quadratic norm-one torus -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Endoscopy.Data.SL2EllipticTorus

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Multiplicative
open GroupScheme.TorusPointsTensorGalois LocalDuality Parameter Weil.Local.SepClosed
open scoped _root_.CategoryTheory.MonObj Classical

universe u v w

attribute [local instance] evaluationTopology

/-- Product of pointwise convergence on the complex dual and the Weil topology. -/
abbrev dualWeilTopology {M : Type u} [AddCommGroup M] {W : Type v} [Group W]
    [TopologicalSpace W] (φ : W →* MulAut (Multiplicative M →* ℂˣ)) :
    TopologicalSpace ((Multiplicative M →* ℂˣ) ⋊[φ] W) :=
  TopologicalSpace.induced SemidirectProduct.equivProd inferInstance

attribute [local instance] dualWeilTopology

variable (F E K : Type u) [Field F] [CharZero F] [Field E] [Field K] [Algebra F E]
  [Algebra F K] [FiniteDimensional F E] [IsSepClosure F K]
  (h₂ : Module.finrank F E = 2) (τ : E →ₐ[F] K)

local notation "T" => WeilGm.normOneCommGroupScheme (CommRingCat.of F) E
local notation "Y" => cocharacterLattice (baseChanged F K T)
local notation "Xdual" => (Multiplicative Y →* ℂˣ)
local notation "cτ" => quadraticCoordinate F E K h₂ τ
local notation "eτ" => dualCoordinate F E K h₂ τ
local notation "ιτ" => dualEmbedding F E K h₂ τ

/-- Evaluation at the chosen generator is a homeomorphism. -/
def dualCoordinateHomeo : Xdual ≃ₜ* ℂˣ where
  toMulEquiv := eτ
  continuous_toFun := by
    have h : Continuous (fun (χ : Xdual) (y : Y) => χ (ofAdd y)) := continuous_induced_dom
    exact (continuous_apply ((cτ).symm 1)).comp h
  continuous_invFun := by
    apply continuous_induced_rng.mpr
    exact continuous_pi fun y => (continuous_id' : Continuous fun z : ℂˣ => z).zpow (cτ y)

theorem continuous_dualEmbedding : Continuous ιτ :=
  continuous_torus.comp (dualCoordinateHomeo F E K h₂ τ).continuous_toFun

private theorem continuous_of_dualEmbedding {R : Type w} [TopologicalSpace R] (z : R → Xdual)
    (h : Continuous (fun r => ιτ (z r))) : Continuous z := by
  have he : Continuous (fun r => eτ (z r)) := by
    apply Units.continuous_iff.mpr
    exact ⟨(Units.continuous_val.comp h).matrix_elem 0 0,
      (Units.continuous_val.comp h).matrix_elem 2 2⟩
  have hi := (dualCoordinateHomeo F E K h₂ τ).continuous_invFun.comp he
  change Continuous (fun r => (eτ).symm (eτ (z r))) at hi
  simpa only [MulEquiv.symm_apply_apply] using hi

variable {W : Type v} [Group W] [TopologicalSpace W] [IsTopologicalGroup W]
  (WE : Subgroup W) (hWE : WE.index = 2)
  (q : W →* (K ≃ₐ[F] K)) (hq : ∀ w, w ∈ WE ↔ (q w).toAlgHom.comp τ = τ)
  (hopen : IsOpen (WE : Set W))

local notation "act" => latticeDualAction (torusAction F K T) q
local notation "LG" => Xdual ⋊[act] W
local notation "H" => endoscopicGroup WE hWE

private def upgrade (σ : W → ComplexGL 3) (hσ : Continuous σ) (e : LG ≃* H)
    (he : ∀ x, (e x).val = (ιτ x.left * σ x.right, x.right)) : LG ≃ₜ* H where
  toMulEquiv := e
  continuous_toFun := by
    have hc : Continuous (fun x : LG => (x.left, x.right)) := continuous_induced_dom
    apply Topology.IsEmbedding.subtypeVal.continuous_iff.mpr
    change Continuous (fun x => (e x).val)
    simp_rw [he]
    exact (((continuous_dualEmbedding F E K h₂ τ).comp hc.fst).mul
      (hσ.comp hc.snd)).prodMk hc.snd
  continuous_invFun := by
    have hi (g : H) : g.val = (ιτ (e.symm g).left * σ (e.symm g).right, (e.symm g).right) := by
      rw [← he, e.apply_symm_apply]
    have hr : Continuous (fun g : H => (e.symm g).right) := by
      have h (g : H) : (e.symm g).right = g.val.2 := congrArg Prod.snd (hi g).symm
      simp_rw [h]
      exact continuous_subtype_val.snd
    have hl : Continuous (fun g : H => (e.symm g).left) := by
      apply continuous_of_dualEmbedding F E K h₂ τ
      have h (g : H) : ιτ (e.symm g).left = g.val.1 * (σ (e.symm g).right)⁻¹ := by
        rw [show g.val.1 = _ from congrArg Prod.fst (hi g)]
        exact (mul_inv_cancel_right _ _).symm
      simp_rw [h]
      exact continuous_subtype_val.fst.mul (hσ.comp hr).inv
    exact continuous_induced_rng.mpr (hl.prodMk hr)

/-- The Weyl representative gives an isomorphism of topological groups. -/
def normOneLHomeo : LG ≃ₜ* (datum WE hWE hopen).group :=
  upgrade F E K h₂ τ WE hWE q (weylHom WE hWE) (continuous_weylHom WE hWE hopen)
    (normOneLEquiv F E K h₂ τ WE hWE q hq hopen)
    (normOneLEquiv_apply F E K h₂ τ WE hWE q hq hopen)

/-- Kaletha's exchange matrix gives an isomorphism of topological groups. -/
def kalethaLHomeo : LG ≃ₜ* (datum WE hWE hopen).group := by
  have hc : Continuous (fun w : W => if w ∈ WE then (1 : ComplexGL 3) else kalethaSwap) := by
    have ho : IsClopen (WE : Set W) := ⟨WE.isClosed_of_isOpen hopen, hopen⟩
    refine continuous_if (fun a ha => ?_) continuousOn_const continuousOn_const
    have hf : frontier {x | x ∈ WE} = ∅ := ho.frontier_eq
    rw [hf] at ha
    exact False.elim ha
  exact upgrade F E K h₂ τ WE hWE q _ hc (kalethaLEquiv F E K h₂ τ WE hWE q hq hopen)
    (kalethaLEquiv_apply F E K h₂ τ WE hWE q hq hopen)

section Local

variable [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [IsSepClosed K]

local notation "pW" => localProjection F K
local notation "WL" => localWeilGroup F K
local notation "localAct" => latticeDualAction (torusAction F K T)
  (ContinuousMonoidHom.toMonoidHom pW)

/-- The L-isomorphism with Kaletha's representative on the local Weil group. -/
def localKalethaLHomeo : Xdual ⋊[localAct] WL ≃ₜ* (localQuadraticDatum τ h₂).group :=
  kalethaLHomeo F E K h₂ τ (weilStabilizer τ pW)
    ((weilStabilizer_index τ pW (localProjection_denseRange F K)).trans h₂)
    (pW).toMonoidHom (mem_weilStabilizer τ pW) (weilStabilizer_isOpen τ pW)

include h₂ τ in
theorem localLGroup_isTopologicalGroup : IsTopologicalGroup (Xdual ⋊[localAct] WL) := by
  let e := localKalethaLHomeo F E K h₂ τ
  exact Topology.IsInducing.isTopologicalGroup e.toMulEquiv e.toHomeomorph.isInducing

theorem localKalethaLHomeo_apply (x : Xdual ⋊[localAct] WL) :
    (localKalethaLHomeo F E K h₂ τ x).val =
      (ιτ x.left * (if x.right ∈ weilStabilizer τ pW then 1 else kalethaSwap), x.right) :=
  kalethaLEquiv_apply F E K h₂ τ (weilStabilizer τ pW)
    ((weilStabilizer_index τ pW (localProjection_denseRange F K)).trans h₂)
    (pW).toMonoidHom (mem_weilStabilizer τ pW) (weilStabilizer_isOpen τ pW) x

theorem localKalethaLHomeo_quadraticKappa :
    (localKalethaLHomeo F E K h₂ τ
      (SemidirectProduct.inl (quadraticKappa F E K h₂ τ).val)).val =
        ((localQuadraticDatum τ h₂).s, (1 : WL)) :=
  kalethaLEquiv_quadraticKappa F E K h₂ τ (weilStabilizer τ pW)
    ((weilStabilizer_index τ pW (localProjection_denseRange F K)).trans h₂)
    (pW).toMonoidHom (mem_weilStabilizer τ pW) (weilStabilizer_isOpen τ pW)

end Local

end Langlands.Endoscopy.Data.SL2EllipticTorus
