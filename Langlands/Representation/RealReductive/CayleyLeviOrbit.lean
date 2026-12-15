import Langlands.Representation.RealReductive.CayleyLeviRotation
import Langlands.Representation.RealReductive.CompactCartanShiftCasimir

/-! # Faithfulness of restriction on the wall fiber -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section

open scoped TensorProduct Classical
open Langlands.LinearLieGroup
namespace Langlands.RealReductive.RealReductiveGroup

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace

universe u v
variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] {R : RealReductiveGroup 𝔸 G}
  {h : LieSubalgebra ℝ R.lieAlgebra}

open private coroot_ne_zero from Langlands.Representation.RealReductive.RealCartanInverseCayley

set_option maxHeartbeats 800000 in
/-- Interpolate adjacent chambers to get a point regular for the compact roots. -/
theorem exists_compactRegular_of_adjacent {t : LieSubalgebra ℝ R.lieAlgebra}
    (ht : R.IsCompactCartan t) {S : Finset (t →ₗ[ℝ] ℂ)} {β : t →ₗ[ℝ] ℂ}
    (ha : R.IsPositiveSystem t ((insert β S : Finset _) : Set _))
    (hb : R.IsPositiveSystem t ((insert (-β) S : Finset _) : Set _))
    (hn : ¬R.IsCompactRoot t β) :
    ∃ X : t, β X = 0 ∧ ∀ γ, R.IsCompactRoot t γ → γ X ≠ 0 := by
  obtain ⟨x,hx,ex⟩ := ha
  obtain ⟨y,_,ey⟩ := hb
  have hxβ : β ∈ R.positiveRootsOf t x := ex ▸ Finset.mem_insert_self _ _
  have hyβ : -β ∈ R.positiveRootsOf t y := ey ▸ Finset.mem_insert_self _ _
  have hp := hxβ.2
  have hq : 0 < -(β y).im := by simpa using hyβ.2
  let X := (-(β y).im) • x + (β x).im • y
  have hpos (γ : t →ₗ[ℝ] ℂ) (hc : R.IsCompactRoot t γ) (hg : 0 < (γ x).im) :
      γ X ≠ 0 := by
    have hm : γ ∈ (insert β S : Finset _) := by
      change γ ∈ ((insert β S : Finset _) : Set _)
      rw [ex]
      exact ⟨hc.1, hg⟩
    have hs := (Finset.mem_insert.mp hm).resolve_left (fun e => hn (e ▸ hc))
    have hy : γ ∈ R.positiveRootsOf t y := by rw [← ey]; exact Finset.mem_insert_of_mem hs
    have hh : 0 < (γ X).im := by
      simp only [X, map_add, map_smul, Complex.add_im, Complex.smul_im, smul_eq_mul]
      exact add_pos (mul_pos hq hg) (mul_pos hp hy.2)
    exact fun e => by simp [e] at hh
  refine ⟨X, ?_, ?_⟩
  · apply Complex.ext
    · exact (compactCartanRootNegation R t ht β hxβ.1).1 X
    simp only [X, map_add, map_smul, Complex.add_im, Complex.smul_im, smul_eq_mul,
      Complex.zero_im]
    ring
  intro γ hc
  have hnz : (γ x).im ≠ 0 := fun e => hx γ hc.1
    (Complex.ext ((compactCartanRootNegation R t ht γ hc.1).1 x) e)
  rcases hnz.lt_or_gt with hneg|hpos'
  · simpa using hpos (-γ) ((R.isCompactRoot_neg_iff ht γ).mpr hc) (by simpa)
  · exact hpos γ hc hpos'

namespace RealCartanRootTriple
variable {α : h →ₗ[ℝ] ℂ} (P : R.RealCartanRootTriple h α)
  (hh : R.IsThetaStableCartan h) (hα : R.IsRealCartanRoot h α)
  (ht : R.IsCompactCartan (P.inverseCayleyCartan hh.1)) (Q : ParabolicPair R)
  (hQ : Q.splitPart = (h.toSubmodule ⊓ R.pSpace).map R.lieAlgebra.toSubmodule.subtype)

local notation "k" => P.inverseCayleyCartan (And.left hh)
local notation "N" => P.inverseCayleyNormal (And.left hh)
local notation "B" => Q.zeroLeviCartan zeroLeviLieAlgebra h
local notation "L" => P.wallLeviForm hh Q hQ
local notation "A" => P.wallLeviCartanEquiv hh hα ht Q hQ
local notation "J" => P.wallLeviTangent hh hα ht Q hQ
variable {S : Finset ((P.inverseCayleyCartan hh.1) →ₗ[ℝ] ℂ)}
  {β : (P.inverseCayleyCartan hh.1) →ₗ[ℝ] ℂ}
  (ha : R.IsPositiveSystem (P.inverseCayleyCartan hh.1) ((insert β S : Finset _) : Set _))
  (hg : R.compactCartanCorootGenerator β = P.inverseCayleyNormal hh.1)
local notation "Δ" => ((insert β S : Finset _) : Set (k →ₗ[ℝ] ℂ))
local notation "V" => P.wallLeviPositiveRoots hh Q hQ S β
local notation "W" => R.compactWeylGroup k
local notation "D" => P.wallLeviWeylMap hh hα ht Q hQ

theorem not_isCompactRoot_inverseCayleyRoot : ¬R.IsCompactRoot k (P.inverseCayleyRoot hh.1) := by
  intro hc
  have hk := R.mem_kAlgebra_iff_complexLieCartan.mp (hc.2 (P.wallPlaneVector_mem hh).1)
  have he : R.lieCartan (P.coroot : R.lieAlgebra) = P.coroot := by
    simpa [wallPlaneVector, TensorProduct.smul_tmul', R.complexLieAlgebraCoefficient_tmul,
      R.complexLieCartan_tmul] using congrArg (R.complexLieAlgebraCoefficient Complex.reLm) hk
  exact coroot_ne_zero P (Submodule.disjoint_def.mp R.isCompl_realKAlgebra_pSpace.disjoint _
    (R.mem_realKAlgebra_iff_lieCartan.mpr he) (R.mem_pSpace.mpr (congrArg Subtype.val P.daggerLie_coroot)))

variable (hb : R.IsPositiveSystem (P.inverseCayleyCartan hh.1) ((insert (-β) S : Finset _) : Set _))
variable [Fintype (R.compactWeylGroup (P.inverseCayleyCartan hh.1))]

include ha hg hb in
set_option maxHeartbeats 1600000 in
theorem wallLeviWeylMap_injOn [ConnectedSpace G] :
    Set.InjOn D ↑(P.wallNormalFiber hh ht β) := by
  intro i hi j hj e
  have hr := IsPositiveSystem.isRoot R _ ha (show β ∈ Δ from Finset.mem_insert_self _ _)
  have hn : ¬R.IsCompactRoot k β := by
    rw [P.eq_inverseCayleyRoot_of_generator hh ht hr hg]
    exact P.not_isCompactRoot_inverseCayleyRoot hh
  obtain ⟨X,hX,hreg⟩ := exists_compactRegular_of_adjacent ht ha hb hn
  have he : discreteSeriesWeylInverse ht i X = discreteSeriesWeylInverse ht j X := by
    let x := (A).symm ((P.compactWallChart hh).symm X).1
    have hx : J x = X := P.wallLeviTangent_proj hh hα ht Q hQ hr hg X hX
    rw [← hx, ← P.wallLeviTangent_weylMap hh hα ht Q hQ hg hr hi, e,
      P.wallLeviTangent_weylMap hh hα ht Q hQ hg hr hj]
  have hfix : R.adjoint ((j.out : G) * (i.out : G)⁻¹) X = X := by
    have hval := congrArg (fun y : k => (y : R.lieAlgebra)) he
    simp only [discreteSeriesWeylInverse, R.coe_cartanConjLieEquiv_symm] at hval
    rw [map_mul, LinearEquiv.mul_apply, hval, R.adjoint_adjoint_inv]
  have h1 := R.compactWeylGroup_mk_eq_one_of_compactRegular ht ha hreg (j.out * i.out⁻¹) hfix
  rw [QuotientGroup.mk_mul, QuotientGroup.mk_inv, QuotientGroup.out_eq', QuotientGroup.out_eq'] at h1
  exact (mul_inv_eq_one.mp h1).symm

/-- The distinct linear actions on the Levi Cartan obtained from the normal-line stabilizer. -/
def wallLeviActions (β : k →ₗ[ℝ] ℂ) : Finset (B →ₗ[ℝ] B) :=
  (P.wallNormalFiber hh ht β).image D

include ha hg hb in
theorem wallKernelSum_eq_actions [ConnectedSpace G] (lam : k →ₗ[ℝ] ℂ) (z : rankOneRootKernel α) :
    P.wallKernelSum hh ht S β lam z = ∑ d ∈ P.wallLeviActions hh hα ht Q hQ β,
      normalizedCompactCharacterTerm V (L lam) (d ((A).symm z)) := by
  rw [wallLeviActions, Finset.sum_image (P.wallLeviWeylMap_injOn hh hα ht Q hQ ha hg hb)]
  exact P.wallKernelSum_eq_levi hh hα ht Q hQ ha hg lam z

include hg in
theorem exists_representative_of_mem_wallLeviActions (hr : R.IsRoot k β)
    {d : B →ₗ[ℝ] B} (hd : d ∈ P.wallLeviActions hh hα ht Q hQ β) :
    ∃ m : Q.zeroLeviSubgroup, m ∈ Q.zeroLevi.maximalCompact ∧
      ∀ x : B, Q.zeroLevi.adjoint m⁻¹ (x : Q.zeroLevi.lieAlgebra) =
        (d x : Q.zeroLevi.lieAlgebra) := by
  obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hd
  exact P.exists_wallLeviWeylMap_representative hh hα ht Q hQ hr hg hj

end RealCartanRootTriple
end Langlands.RealReductive.RealReductiveGroup
