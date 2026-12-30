import Langlands.Endoscopy.Weighted.FacetMotionComparison
import Langlands.Endoscopy.Weighted.FacetSplitChartRelations
import Langlands.Endoscopy.Weighted.FacetSplitAutomorphism
import Langlands.Endoscopy.Weighted.WeylUnitCentralizerProof
import Mathlib.Algebra.Module.Submodule.Union

/-! # Rigidity of the toral tangent space for an origin chart -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.Facet

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Ngo Nonstandard
open Langlands.GroupScheme
open scoped CategoryTheory.MonObj GeometricLie

universe i x y r u
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000
set_option maxRecDepth 12000

variable {D : BasedDatum.{i,x,y}} {R : Set D.I} {k : Type r} [Field k] [Finite k] {N : ℕ}

local notation "Ω" => AlgebraicClosure k

omit [Finite k] in
/-- Over the algebraic closure one can avoid every absolute root hyperplane. -/
private theorem regular_residue (hp : WaldspurgerGood N (ringChar k))
    (hr : Module.finrank ℤ D.X ≤ N) : ∃ X : ToralPoint D Ω, ToralRegular X := by
  let ev (a : D.I) : ToralPoint D Ω →ₗ[Ω] Ω :=
    { toFun := fun X => X (D.datum.root a)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have h (a : D.I) : LinearMap.ker (ev a) ≠ ⊤ := by
    let b : (Set.univ : Set D.I) := ⟨a, Set.mem_univ _⟩
    intro htop
    have hzero : toralCoroot Ω b ∈ LinearMap.ker (ev a) := htop.symm ▸ Submodule.mem_top
    change toralCoroot Ω b (D.datum.root a) = 0 at hzero
    rw [toralCoroot_apply] at hzero
    change (D.datum.pairing a a : Ω) = 0 at hzero
    rw [D.datum.pairing_same, Int.cast_ofNat] at hzero
    exact two_ne_zero_bar hp hr b hzero
  obtain ⟨X, hX⟩ := Submodule.exists_forall_notMem_of_forall_ne_top (fun a => LinearMap.ker (ev a)) h
  exact ⟨X, fun a => fun h => hX a (LinearMap.mem_ker.mpr h)⟩

/-- A single regular tangent suffices for the rigidity assertion. -/
theorem SplitChart.torus_of_fixes_tangent (S : SplitChart R k)
    (hp : WaldspurgerGood N (ringChar k)) (hr : Module.finrank ℤ D.X ≤ N)
    (d : GeometricLie.Points Ω S.G)
    (hd : ∀ v, adjoint S.G Ω d (S.expand (v, 0)) = S.expand (v, 0)) : ∃ t, S.point t = d := by
  let G := (GroupScheme.baseChange (algebraBaseMap k Ω)).obj S.G
  let : IsAffineHom G.X.hom := by
    change IsAffineHom (Limits.pullback.snd S.G.X.hom (algebraBaseMap k Ω))
    infer_instance
  obtain ⟨X, hX⟩ := regular_residue hp hr
  obtain ⟨ξ, hξ, he⟩ := S.toral X
  have hw := weyl_isUnit_of_good_bar S.L hp hr
  have hc := GeometricLie.weylUnitCentralizer G S.p.toSplitPinning hw ξ (S.L.coordinates X)
    hξ (S.L.unit_discriminant hX)
  obtain ⟨g, rfl⟩ := (Lie.affineBaseChangeEquiv k Ω S.G Ω).surjective d
  let V := toralVector S.p.toSplitPinning ξ
  have hmem : g ∈ (Lie.elementCentralizer G V.toMul).carrier
      ((algSpec (CommRingCat.of Ω)).obj (Opposite.op (CommAlgCat.of Ω Ω))) := by
    rw [Lie.mem_elementCentralizer_adjoint_iff, lieKernelMapLinear_ofId_self']
    apply (Lie.kernelBaseChangeLinearEquiv k Ω S.G Ω).injective
    rw [Lie.kernelBaseChangeLinearEquiv_adjoint]
    exact he ▸ hd X
  rw [← hc.2, SubgroupFunctor.mem_range] at hmem
  obtain ⟨t, ht⟩ := hmem
  exact ⟨t, congrArg (Lie.affineBaseChangeEquiv k Ω S.G Ω) ht⟩

theorem originToralRigidity : OriginToralRigidityStatement.{i,x,y,r} := by
  intro D I R k _ _ N hp hr W S _ _
  exact S.torus_of_fixes_tangent hp hr

theorem originRestriction_of_sectionRestriction (hs : OriginSectionRestrictionStatement.{i,x,y,r,u}) :
    OriginRestrictionStatement.{i,x,y,r,u} := originRestriction_of_sections originToralRigidity hs

end Langlands.Endoscopy.Weighted.Facet
