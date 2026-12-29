import Langlands.Representation.RealReductive.VoganCuspidalRoots
import Langlands.Representation.RealReductive.CayleyChainRegularity

/-! # Compact degrees and determinant characters at the two chambers -/
noncomputable section
set_option autoImplicit false
namespace Langlands.RealReductive.VoganCharacterData
open RealReductiveGroup Module
attribute [local instance 100] LieRing.ofAssociativeRing
universe u v w
variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] {R : RealReductiveGroup A G}
  (γ : VoganCharacterData R) (P : ParabolicPair R) (hp : P.splitPart = γ.cartan.ambientSplitLie)
local notation "C" => γ.cartan
local notation "Q" => γ.thetaParabolic
local notation "S" => γ.splitFirst P hp
local notation "T" => γ.compactFirst P hp
local notation "W" => Module.Dual ℂ γ.cartan.complexLie
local notation "p" => γ.splitDegree P hp
local notation "q" => γ.compactDegree

theorem splitDegree_theta (α : W) : (p) ((C).thetaWeight α) = -(p) α := by
  let X : (C).splitLie := ⟨_,ParabolicPair.inclusion_mem_cartan_pSpace hp P.regularElement⟩
  exact congrArg Complex.re ((C).thetaWeight_split α X)

theorem compactDegree_theta (α : W) : (q) ((C).thetaWeight α) = (q) α :=
  congrArg (fun z : ℂ => -z.im) ((C).thetaWeight_compact α ((C).compactDual γ.weight))

theorem splitFirst_compact : (C).compactRootSum (S) = (C).compactRootSum γ.imaginaryPositive := by
  refine le_antisymm ((C).compactRootSum_le ?_) ((C).compactRootSum_mono ?_)
  · intro α ha ht
    have h : 0 ≤ (p) ((C).thetaWeight α) := ht.2.elim le_of_lt fun e => le_of_eq e.1.symm
    rw [γ.splitDegree_theta P hp,neg_nonneg] at h
    obtain ⟨he,hq⟩ := ha.2.resolve_left (not_lt_of_ge h)
    exact ⟨(γ.imaginary_iff_splitDegree_zero P hp ha.1).mpr he,hq⟩
  · rw [γ.splitFirst_eq P hp]; exact Set.subset_union_right

theorem compactFirst_compact : (C).compactRootSum (T) = (Q).compactNilradical := by
  unfold VoganThetaParabolic.compactNilradical
  rw [γ.thetaNilradical_eq]
  refine le_antisymm ((C).compactRootSum_le ?_) ((C).compactRootSum_mono ?_)
  · intro α ha ht
    refine ⟨ha.1,ha.2.resolve_right ?_⟩
    rintro ⟨hz,hs⟩
    have he := ht.2
    rw [γ.compactDegree_theta,γ.splitDegree_theta P hp,hz] at he
    exact (not_lt_of_ge (neg_nonpos.mpr hs.le)) ((he.resolve_left (lt_irrefl _)).2)
  · exact fun _ ha => ⟨ha.1,Or.inl ha.2⟩

theorem compactFirst_degree : (Q).degree = finrank ℂ ((C).compactRootSum (T)) := by
  rw [γ.compactFirst_compact P hp,(Q).degree_eq_finrank]

private theorem det_intertwined {M N : Type u} [AddCommGroup M] [Module ℂ M] [AddCommGroup N]
    [Module ℂ N] (e : M ≃ₗ[ℂ] N) (f : Module.End ℂ M) (g : Module.End ℂ N)
    (h : ∀ x, e (f x) = g (e x)) : LinearMap.det f = LinearMap.det g := by
  have he : g = e.toLinearMap.comp (f.comp e.symm.toLinearMap) := by
    ext1 x
    exact (congrArg g (e.apply_symm_apply x).symm).trans (h (e.symm x)).symm
  rw [he,LinearMap.det_conj]

local notation "B" => γ.alignedPair P hp

set_option maxHeartbeats 700000 in
theorem compactFirst_character {δ : (B).zeroLeviSubgroup →* ℂˣ} {ν : (B).ComplexDual}
    (h : γ.HasThetaStableData (Q) (B) δ ν) (k : (B).zeroLevi.maximalCompact) :
    ((Q).mixedCharacter (B) δ k : ℂ) = γ.polarizationCharacter (T) (h.compactCartanEquiv k) := by
  rw [h.mixedCharacter_eq]
  change _ = (γ.compactCharacter (h.compactCartanEquiv k) : ℂ) *
    LinearMap.det ((C).compactRootAction (T) (h.compactCartanEquiv k))
  refine congrArg (_ * ·) (det_intertwined (LinearEquiv.ofEq _ _ (γ.compactFirst_compact P hp).symm) _ _ ?_)
  intro x
  apply Subtype.ext
  exact VoganThetaParabolic.pairAdjoint_eq_complexAdjoint
    ((Q).levi.compactInclusion ((B).zeroLeviCompactMap k)) x.val

namespace CuspidalPresentation
variable {γ P} (D : CuspidalPresentation.{u,v,w} γ P)
local notation "j" => P.zeroLeviRealization.complexInclusion

include hp in
theorem compactNilradical_map : D.borel.compactNilradical.map (j).toLinearMap =
    (C).compactRootSum (S) := by
  rw [γ.splitFirst_compact P hp,VoganCartan.compactRootSum,← D.borelNilradical_map hp]
  have hk (x : P.zeroLevi.complexLieAlgebra) : (j) x ∈ R.kAlgebra ↔ x ∈ P.zeroLevi.kAlgebra := by
    rw [P.zeroLeviComplex_eq,P.zeroLeviComplexInclusion_mem_kAlgebra_iff]
  apply le_antisymm
  · rintro _ ⟨x,⟨hx,hk'⟩,rfl⟩
    exact ⟨⟨x,hx,rfl⟩,(hk x).mpr hk'⟩
  · rintro _ ⟨⟨x,hx,rfl⟩,hk'⟩
    exact ⟨x,⟨hx,(hk x).mp hk'⟩,rfl⟩

/-- Compact Borel nilradical identified with the compact part of the
split-first chamber by the complex inclusion of the zero Levi. -/
def compactNilEquiv : D.borel.compactNilradical ≃ₗ[ℂ] (C).compactRootSum (S) := by
  let f : P.zeroLevi.complexLieAlgebra →ₗ[ℂ] R.complexLieAlgebra := (j).toLinearMap
  have he : D.borel.compactNilradical.map f = (C).compactRootSum (S) := D.compactNilradical_map hp
  exact (Submodule.equivMapOfInjective f (show Function.Injective f from P.zeroLeviComplex_injective)
    D.borel.compactNilradical).trans (LinearEquiv.ofEq _ _ he)

theorem splitFirst_degree : D.borel.degree = finrank ℂ ((C).compactRootSum (S)) :=
  (D.compactNilEquiv hp).finrank_eq

set_option maxHeartbeats 700000 in
theorem splitFirst_character (k : D.borel.levi.group.maximalCompact) :
    (D.cuspidalCharacter k : ℂ) = γ.polarizationCharacter (S) (D.compactCartanEquiv k) := by
  rw [D.cuspidalCharacter_eq]
  change _ = (γ.compactCharacter (D.compactCartanEquiv k) : ℂ) *
    LinearMap.det ((C).compactRootAction (S) (D.compactCartanEquiv k))
  refine congrArg (_ * ·) (det_intertwined (D.compactNilEquiv hp) _ _ ?_)
  intro x
  apply Subtype.ext
  let m := D.borel.levi.compactInclusion k
  exact (P.zeroLeviRealization.map_pairAdjoint m x.val).trans
    (VoganThetaParabolic.pairAdjoint_eq_complexAdjoint (P.zeroLeviRealization.compactInclusion m) _)
end CuspidalPresentation
end Langlands.RealReductive.VoganCharacterData
