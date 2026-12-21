import Langlands.Representation.RealReductive.CayleyDominantChamber

/-! # Doubling a sum of limits at a common parameter -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Langlands.Archimedean Langlands.LinearLieGroup
open scoped Classical Langlands.RealReductive
namespace Langlands.RealReductive.RealReductiveGroup
attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace
universe u v w i j k l
variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] {R : RealReductiveGroup A G}
set_option maxHeartbeats 1800000

/-- An orthogonal sum of unitary limits on a fixed compact Cartan at a
fixed compact-regular parameter. The positive systems may vary. -/
def HasLimitSumAt (R : RealReductiveGroup A G) (t : LieSubalgebra ℝ R.lieAlgebra)
    (lam : t →ₗ[ℝ] ℂ) (π : HilbertRepresentation.{v,i} G) (n : ℕ) : Prop :=
  R.IsCompactCartan t ∧ R.IsRegularOnCompactRoots lam ∧ π.IsUnitary ∧
    ∃ δ : Fin n → HilbertRepresentation.{v,w} G, π.IsOrthogonalSumOf δ ∧
      ∀ a, (δ a).IsUnitary ∧ ∃ Δ, R.IsLimitOfDiscreteSeries t lam Δ (δ a)

theorem HasLimitSumAt.hasFineInductionSum [ConnectedSpace G] {t : LieSubalgebra ℝ R.lieAlgebra}
    {lam : t →ₗ[ℝ] ℂ} {P : ParabolicPair R} {σ : HilbertRepresentation.{v,i} P.zeroLeviSubgroup}
    {ν : P.ComplexDual} {n : ℕ}
    (h : R.HasLimitSumAt.{u,v,w,max v i} t lam (P.normalizedInduction σ ν) n) :
    P.HasFineInductionSum σ ν n := by
  obtain ⟨ht,hr,hu,δ,hδ,hl⟩ := h
  choose Δ hΔ using fun a => (hl a).2
  obtain ⟨ρ,hρ,hf⟩ := exists_fineLimitSum_of_regularOnCompactRoots.{u,v,i,max v i,w}
    Δ hδ hr (fun a => ⟨hΔ a,(hl a).1⟩)
  exact P.hasFineInductionSum_of_fineLimits σ ν R.isInnerType_of_connectedSpace ⟨t,ht⟩ hu
    ρ hρ (fun a => (hf a).2)

namespace RealCartanRootTriple
attribute [local instance] connectedComponentNormal wallLeviExtension_normal
variable {h : LieSubalgebra ℝ R.lieAlgebra} {α : h →ₗ[ℝ] ℂ}
  (C : R.RealCartanRootTriple h α) (hh : R.IsThetaStableCartan h)
  (ht : R.IsCompactCartan (C.inverseCayleyCartan hh.1)) (Q : ParabolicPair R)
  (hQ : Q.splitPart = (h.toSubmodule ⊓ R.pSpace).map R.lieAlgebra.toSubmodule.subtype)
local notation "T" => C.inverseCayleyCartan (And.left hh)
local notation "β" => C.inverseCayleyRoot (And.left hh)
local notation "M" => Q.zeroLeviSubgroup
local notation "H" => Subgroup.connectedComponentOfOne M
local notation "D" => Q.zeroLevi.identityComponent
local notation "hU" => C.connectedComponent_le_wallLeviExtension hh ht Q hQ
local notation "c" => C.wallLeviExtensionSign hh ht Q hQ

variable {S : Finset (C.inverseCayleyCartan hh.1 →ₗ[ℝ] ℂ)}
  {γ lam : C.inverseCayleyCartan hh.1 →ₗ[ℝ] ℂ}
local notation "Δ" => ((insert β S : Finset _) : Set (T →ₗ[ℝ] ℂ))
local notation "t₁" => Q.zeroLevi.identityComponentCartanSubalgebra (Q.zeroLeviCartan zeroLeviLieAlgebra h)
local notation "L" => C.wallLeviConnectedParameter hh Q hQ

variable [ConnectedSpace G]

include ht in
/-- A single signed coefficient gives an adjacent pair in the common
parameter form. -/
theorem hasLimitSumAt_of_wallLeviLimit [Fintype (Q.zeroLeviSubgroup ⧸ C.wallLeviExtension hh ht Q hQ)]
    {σ : HilbertRepresentation.{v,i} M} (hα : R.IsRealCartanRoot h α)
    (hR : R.IsConnectedRealPoints) (hw : R.IsCompactRegularWall S β lam)
    (hs : C.IsWallLeviLimit hh ht Q hQ S lam σ) :
    R.HasLimitSumAt.{u,v,w,max v i} T lam (Q.normalizedInduction σ 0) 2 := by
  obtain ⟨hΔ,hb,hn,hd,hz,hi,hr⟩ := hw
  obtain ⟨hu,ρ,hρ,hf⟩ := C.exists_adjacentLimits_of_wallLeviLimit.{u,v,w,i}
    hh ht Q hQ hα hR hΔ hb hn hd hz hi hr hs
  let e : Fin 2 ≃ Bool := (Fintype.equivFin Bool).symm
  exact ⟨ht,hr,Q.isUnitary_normalizedInduction σ 0 R.isInnerType_of_connectedSpace hu (fun _ => rfl),
    fun a => ρ (e a),hρ.reindex e,fun a => ⟨(hf (e a)).2.2,_,(hf (e a)).1⟩⟩

include ht in
/-- Lift the chamber of any unitary connected limit at the restricted
parameter. -/
theorem exists_connectedWallTerm_of_limit (hα : R.IsRealCartanRoot h α)
    (hw : R.IsCompactRegularWall S β lam) {δ : HilbertRepresentation.{v,i} H}
    (hu : δ.IsUnitary) {Φ : Set (t₁ →ₗ[ℝ] ℂ)}
    (hl : (D).IsLimitOfDiscreteSeries t₁ (L lam) Φ δ) :
    ∃ U, C.IsConnectedWallTerm hh Q hQ U lam (wallResidualSign S β lam) δ := by
  obtain ⟨U,⟨hΔ,hb,hn,hd,hz,hi,hr⟩,he,rfl⟩ := C.hasSignedWallLift_of_dominant hh ht Q hQ hα hw
    hl.2.2.1 hl.2.2.2.1
  exact ⟨U,hΔ,hb,hn,hd,hz,hi,hr,he,hu,hl⟩

variable (P : ParabolicPair R) (hle : Q.splitPart ≤ P.splitPart)
  (σ : HilbertRepresentation.{v,w} P.zeroLeviSubgroup) (ν : P.ComplexDual)
  (τ : HilbertRepresentation.{v,k} (Q.zeroLeviParabolic P hle).componentPair.zeroLeviSubgroup)
local notation "B" => Q.zeroLeviParabolic P hle
local notation "σ₀" => Q.zeroLeviParabolicCoefficient P hle σ
local notation "ν₀" => Q.zeroLeviParabolicInnerParameter P hle ν
local notation "m" => C.innerWallSign hh ht Q hQ B
local notation "I₀" => ParabolicPair.normalizedInduction (ParabolicPair.componentPair B) τ ν₀

/-- At a compact-regular wall, the parameter alone suffices to match the
connected inner limits to outer chambers. One signed extension of the
inner coefficient produces twice as many terms. -/
theorem hasLimitSumAt_of_innerInduction (hα : R.IsRealCartanRoot h α)
    (hR : R.IsConnectedRealPoints) (hu : σ.IsUnitary) (hν : ∀ X, (ν X).re = 0)
    (hclosed : ∀ ξ ∈ P.positiveRoots, 0 ≤ ξ (Submodule.inclusion hle Q.regularElement))
    (hz : ∀ X, ν (Submodule.inclusion hle X) = 0)
    (hw : R.IsCompactRegularWall S β lam)
    (hm : (B).IsComponentExtensionInduction σ₀ τ hU m (c).property (wallResidualSign S β lam))
    {n : ℕ} (hs : (D).HasLimitSumAt.{u,v,i,max v k} t₁ (L lam) I₀ n) :
    R.HasLimitSumAt.{u,v,l,max v w} T lam (P.normalizedInduction σ ν) (2 * n) := by
  obtain ⟨_,_,_,δ,hδ,hf⟩ := hs
  choose U hU₀ using fun a => C.exists_connectedWallTerm_of_limit hh ht Q hQ hα hw
    (hf a).1 (hf a).2.choose_spec
  obtain ⟨ρ,hρ,hlim⟩ := C.exists_adjacentSum_of_innerInduction.{u,v,w,i,0,k,l}
    hh ht Q hQ P hle σ ν τ U (fun _ => lam) hα hR hu hν hclosed hz hm hδ hU₀
  have hc : Fintype.card (Σ _ : Fin n, Bool) = 2 * n := by
    simp [Fintype.card_sigma,Nat.mul_comm]
  let e := (Fintype.equivFinOfCardEq hc).symm
  exact ⟨ht,hw.2.2.2.2.2.2,P.isUnitary_normalizedInduction σ ν R.isInnerType_of_connectedSpace hu hν,
    fun a => ρ (e a),hρ.reindex e,fun a => ⟨(hlim (e a)).2.2,_,(hlim (e a)).1⟩⟩

end RealCartanRootTriple
end Langlands.RealReductive.RealReductiveGroup
