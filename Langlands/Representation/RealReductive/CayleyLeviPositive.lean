import Langlands.Representation.RealReductive.CayleyLeviRoots
import Langlands.Representation.RealReductive.CompactResidualWeight

/-! # Restriction of the positive system and the normalized character term to the Levi -/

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
  {h c : LieSubalgebra ℝ R.lieAlgebra}

open private trace_compactDirection_cartan from
  Langlands.Representation.RealReductive.RealCartanInverseCayleyRoot

/-- The normalized compact character factor at a logarithm, before Weyl summation. -/
def normalizedCompactCharacterTerm (S : Finset (c →ₗ[ℝ] ℂ)) (lam : c →ₗ[ℝ] ℂ) (y : c) : ℂ :=
  Complex.exp ((lam - rho (S : Set (c →ₗ[ℝ] ℂ))) y) *
    ∏ γ ∈ S, (‖1 - Complex.exp (-(γ y))‖ : ℂ) / (1 - Complex.exp (-(γ y)))

namespace RealCartanRootTriple
variable {α : h →ₗ[ℝ] ℂ} (P : R.RealCartanRootTriple h α)
  (hh : R.IsThetaStableCartan h) (hα : R.IsRealCartanRoot h α)
  (ht : R.IsCompactCartan (P.inverseCayleyCartan hh.1)) (Q : ParabolicPair R)
  (hQ : Q.splitPart = (h.toSubmodule ⊓ R.pSpace).map R.lieAlgebra.toSubmodule.subtype)

local notation "Z" => rankOneRootKernel α
local notation "k" => P.inverseCayleyCartan (And.left hh)
local notation "T" => P.inverseCayleyTangent (And.left hh)
local notation "N" => P.inverseCayleyNormal (And.left hh)
local notation "B" => Q.zeroLeviCartan zeroLeviLieAlgebra h
local notation "L" => P.wallLeviForm hh Q hQ
local notation "A" => P.wallLeviCartanEquiv hh hα ht Q hQ

include ht in
set_option maxHeartbeats 1300000 in
/-- The normalized compact coroot of the transformed real root is the compact normal. -/
theorem corootGenerator_inverseCayleyRoot :
    R.compactCartanCorootGenerator (P.inverseCayleyRoot hh.1) = N := by
  let β := P.inverseCayleyRoot hh.1
  have hr : R.IsRoot k β := (P.inverseCayleyRoot_isNoncompact hh).1.1.1
  let H := R.compactCartanCorootGenerator β
  have hv : β H = 2 * Complex.I := compactCartanCorootGenerator_value ht hr
  have hn : β N = 2 * Complex.I := by
    rw [show β = P.inverseCayleyRoot hh.1 from rfl,
      P.inverseCayleyRoot_apply hh.1 N 0 1 (by simp; rfl)]
    simp
  let D := H - N
  have hD : β D = 0 := by rw [show D = H - N from rfl, map_sub, hv, hn, sub_self]
  have hN : R.lieAlgebraTraceForm (N : R.lieAlgebra) (D : R.lieAlgebra) = 0 := by
    obtain ⟨z,_,r,he⟩ := (P.mem_inverseCayleyCartan hh.1 D).mp D.property
    have hzero := P.inverseCayleyRoot_apply hh.1 D z r he
    rw [show P.inverseCayleyRoot hh.1 D = 0 from hD] at hzero
    have hr0 : r = 0 := by simpa [eq_comm] using hzero
    rw [hr0, zero_smul, add_zero] at he
    rw [he]
    exact trace_compactDirection_cartan P hh.1 z
  have hH : R.lieAlgebraTraceForm (H : R.lieAlgebra) (D : R.lieAlgebra) = 0 := by
    have hV := R.isCorootVector_corootVector k (R.existsUnique_isCorootVector ht.1 β).exists D
    rw [hD, Complex.zero_im, neg_eq_zero] at hV
    change R.lieAlgebraTraceForm ((2 / R.rootPairing k β β) •
      (R.corootVector k β : R.lieAlgebra)) (D : R.lieAlgebra) = 0
    rw [map_smul, LinearMap.smul_apply, R.lieAlgebraTraceForm_apply]
    exact (congrArg ((2 / R.rootPairing k β β) • ·) hV).trans (smul_zero _)
  change H = N
  apply sub_eq_zero.mp
  by_contra hd
  have hp := R.lieAlgebraTraceForm_daggerLie_pos (show (D : R.lieAlgebra) ≠ 0 from
    fun he => hd (Subtype.ext he))
  have hdag : R.daggerLie (D : R.lieAlgebra) = -(D : R.lieAlgebra) :=
    Subtype.ext (R.mem_realKAlgebra.mp (ht.2 D.property))
  rw [hdag, map_neg] at hp
  change 0 < -R.lieAlgebraTraceForm ((H : R.lieAlgebra) - (N : R.lieAlgebra)) D at hp
  rw [map_sub, LinearMap.sub_apply, hH, hN, sub_zero, neg_zero] at hp
  exact lt_irrefl _ hp

variable {S : Finset ((P.inverseCayleyCartan hh.1) →ₗ[ℝ] ℂ)}
  {β : (P.inverseCayleyCartan hh.1) →ₗ[ℝ] ℂ}
  (ha : R.IsPositiveSystem (P.inverseCayleyCartan hh.1) ((insert β S : Finset _) : Set _))
  (hg : R.compactCartanCorootGenerator β = P.inverseCayleyNormal hh.1)
local notation "U" => wallOrthogonalRoots S β
local notation "Δ" => ((insert β S : Finset _) : Set (k →ₗ[ℝ] ℂ))

/-- The image in the Levi of the positive roots orthogonal to the distinguished root. -/
def wallLeviPositiveRoots (S : Finset (k →ₗ[ℝ] ℂ)) (β : k →ₗ[ℝ] ℂ) : Finset (B →ₗ[ℝ] ℂ) :=
  (wallOrthogonalRoots S β).image (L)

local notation "V" => P.wallLeviPositiveRoots hh Q hQ S β

include ht ha hg in
theorem mem_wallOrthogonalRoots_iff (γ : k →ₗ[ℝ] ℂ) :
    γ ∈ U ↔ γ ∈ Δ ∧ γ N = 0 := by
  constructor
  · intro hm
    exact ⟨Finset.mem_insert_of_mem (Finset.mem_filter.mp hm).1,
      hg ▸ wallOrthogonalRoot_generator_eq_zero ht ha hm⟩
  · rintro ⟨hm,hz⟩
    refine Finset.mem_filter.mpr ⟨?_, ?_⟩
    · rcases Finset.mem_insert.mp hm with rfl | hs
      · have hv := compactCartanCorootGenerator_value ht (IsPositiveSystem.isRoot R _ ha hm)
        rw [hg, hz] at hv
        simp at hv
      · exact hs
    · rw [R.compactCartanCorootEvaluation_eq_im_generator, hg, hz, Complex.zero_im]

include ht hα ha hg in
set_option maxHeartbeats 1300000 in
theorem wallLeviPositiveRoots_isPositiveSystem :
    Q.zeroLevi.IsPositiveSystem B (V : Set (B →ₗ[ℝ] ℂ)) := by
  obtain ⟨x,hx,he⟩ := ha
  have ha' : R.IsPositiveSystem k Δ := ⟨x,hx,he⟩
  obtain ⟨⟨z,r⟩,heq⟩ := (P.compactWallChart hh).surjective x
  have hev (γ : k →ₗ[ℝ] ℂ) (hz : γ N = 0) : L γ ((A).symm z) = γ x := by
    rw [P.wallLeviForm_apply_symm, ← heq]
    change γ (T z) = γ (T z + r • N)
    rw [map_add, map_smul, hz, smul_zero, add_zero]
  have hb := P.wallLeviForm_bijOn hh hα ht Q hQ
  refine ⟨(A).symm z, ?_, ?_⟩
  · intro δ hδ
    obtain ⟨γ,⟨hr,hz⟩,rfl⟩ := hb.surjOn hδ
    rw [hev _ hz]
    exact hx _ hr
  · ext δ
    change δ ∈ (U).image (L) ↔ Q.zeroLevi.IsRoot B δ ∧ 0 < (δ ((A).symm z)).im
    rw [Finset.mem_image]
    constructor
    · rintro ⟨γ,hγ,rfl⟩
      obtain ⟨hm,hz⟩ := (P.mem_wallOrthogonalRoots_iff hh ht ha' hg γ).mp hγ
      rw [he] at hm
      rw [hev _ hz]
      exact ⟨hb.mapsTo ⟨hm.1,hz⟩, hm.2⟩
    · rintro ⟨hr,hpos⟩
      obtain ⟨γ,⟨hγ,hz⟩,rfl⟩ := hb.surjOn hr
      rw [hev _ hz] at hpos
      refine ⟨γ, (P.mem_wallOrthogonalRoots_iff hh ht ha' hg γ).mpr ⟨?_,hz⟩,rfl⟩
      rw [he]
      exact ⟨hγ,hpos⟩

include ht hα ha hg in
theorem wallLeviForm_injOn_orthogonal : Set.InjOn (L) (U : Set (k →ₗ[ℝ] ℂ)) :=
  (P.wallLeviForm_injOn hh hα ht Q hQ).mono fun γ hm =>
    ((P.mem_wallOrthogonalRoots_iff hh ht ha hg γ).mp hm).2

include ht hα ha hg in
theorem wallLeviForm_rho :
    L (rho (U : Set (k →ₗ[ℝ] ℂ))) = rho (V : Set (B →ₗ[ℝ] ℂ)) := by
  rw [rho, rho, finsum_mem_coe_finset (fun γ => γ) U, finsum_mem_coe_finset (fun γ => γ) V,
    map_smul, map_sum, wallLeviPositiveRoots,
    Finset.sum_image (P.wallLeviForm_injOn_orthogonal hh hα ht Q hQ ha hg)]

include ha hg in
set_option maxHeartbeats 850000 in
theorem wallKernelTerm_eq_levi (lam : k →ₗ[ℝ] ℂ) (z : Z) :
    wallKernelTerm S β lam (T z) = normalizedCompactCharacterTerm V (L lam) ((A).symm z) := by
  rw [wallKernelTerm, normalizedCompactCharacterTerm,
    ← P.wallLeviForm_rho hh hα ht Q hQ ha hg, ← map_sub,
    P.wallLeviForm_apply_symm, wallLeviPositiveRoots,
    Finset.prod_image (P.wallLeviForm_injOn_orthogonal hh hα ht Q hQ ha hg)]
  simp only [P.wallLeviForm_apply_symm]

end RealCartanRootTriple
end Langlands.RealReductive.RealReductiveGroup
