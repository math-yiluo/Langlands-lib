import Langlands.Representation.RealReductive.CayleyWallLimitComparison
import Langlands.Representation.RealReductive.LimitHilbertModel
import Langlands.Representation.RealReductive.CayleyComponentLimits

/-! # The compact regular wall formula with arbitrary Hilbert models -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Langlands.Archimedean Langlands.LinearLieGroup
open scoped Classical Langlands.RealReductive
namespace Langlands.RealReductive
attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace
universe u v w i j
variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] {R : RealReductiveGroup A G}
set_option maxHeartbeats 2100000

namespace RealReductiveGroup

/-- Transfer a finite sum of compact-regular unitary limits to any Hilbert
universe while keeping the individual positive systems. -/
theorem exists_fineLimitSum_of_regularOnCompactRoots [ConnectedSpace G]
    {t : LieSubalgebra ℝ R.lieAlgebra} {lam : t →ₗ[ℝ] ℂ} {π : HilbertRepresentation.{v,i} G}
    {ι : Type*} [Fintype ι] (Δ : ι → Set (t →ₗ[ℝ] ℂ)) {δ : ι → HilbertRepresentation.{v,j} G}
    (hs : π.IsOrthogonalSumOf δ) (hr : R.IsRegularOnCompactRoots lam)
    (hd : ∀ a, R.IsLimitOfDiscreteSeries t lam (Δ a) (δ a) ∧ (δ a).IsUnitary) :
    ∃ ρ : ι → HilbertRepresentation.{v,w} G, π.IsOrthogonalSumOf ρ ∧
      ∀ a, R.IsLimitOfDiscreteSeries t lam (Δ a) (ρ a) ∧ R.IsFineLimit (ρ a) ∧ (ρ a).IsUnitary := by
  obtain ⟨_,hf,_,_⟩ := id hs
  choose ρ hρ e he using fun a => (hd a).1.exists_model.{u,v,j,w} (hf a).1
  refine ⟨ρ,hs.of_summandIsometries (fun a => (e a).symm) ?_,fun a => ⟨hρ a,?_,?_⟩⟩
  · exact fun a => symm_intertwining_of_linearIsometryEquiv (e a) (he a)
  · exact hr.isFineLimit (hρ a) (HilbertRepresentation.IsIrreducible.of_linearIsometryEquiv
      (e a) (he a) (hf a).1)
  · exact HilbertRepresentation.IsUnitary.of_linearIsometryEquiv (e a) (he a) (hd a).2

namespace RealCartanRootTriple
attribute [local instance] connectedComponentNormal wallLeviExtension_normal
variable {h : LieSubalgebra ℝ R.lieAlgebra} {α : h →ₗ[ℝ] ℂ}
  (C : R.RealCartanRootTriple h α) (hh : R.IsThetaStableCartan h)
  (ht : R.IsCompactCartan (C.inverseCayleyCartan hh.1)) (Q : ParabolicPair R)
  (hQ : Q.splitPart = (h.toSubmodule ⊓ R.pSpace).map R.lieAlgebra.toSubmodule.subtype)
  [Fintype (Q.zeroLeviSubgroup ⧸ C.wallLeviExtension hh ht Q hQ)]
  {S : Finset (C.inverseCayleyCartan hh.1 →ₗ[ℝ] ℂ)} {lam : C.inverseCayleyCartan hh.1 →ₗ[ℝ] ℂ}
local notation "T" => C.inverseCayleyCartan (And.left hh)
local notation "β" => C.inverseCayleyRoot (And.left hh)
local notation "M" => Q.zeroLeviSubgroup
local notation "H" => Subgroup.connectedComponentOfOne M
local notation "hU" => C.connectedComponent_le_wallLeviExtension hh ht Q hQ
local notation "c" => C.wallLeviExtensionSign hh ht Q hQ
local notation "a₀" => wallResidualSign S β lam
local notation "Δ" => ((insert β S : Finset _) : Set (T →ₗ[ℝ] ℂ))

/-- Comparison of wall inductions with independent choices of Hilbert universe. -/
theorem wallLeviLimit_isometricEquiv {δ : HilbertRepresentation.{v,w} M} {τ : HilbertRepresentation.{v,i} M}
    (hδ : C.IsWallLeviLimit hh ht Q hQ S lam δ) (hτ : C.IsWallLeviLimit hh ht Q hQ S lam τ) :
    ∃ e : δ.Space ≃ₗᵢ[ℂ] τ.Space, ∀ g x, e (δ.action g x) = τ.action g (e x) := by
  let : ConnectedSpace H := isConnected_iff_connectedSpace.mp isConnected_connectedComponent
  obtain ⟨σ,hi,hu,hσ,h⟩ := hδ
  obtain ⟨σ',_,hu',hσ',h'⟩ := hτ
  obtain ⟨f,hf⟩ := hσ.isometricEquiv hσ' hi hu hu'
  have hm : HilbertRepresentation.IsScalarExtensionInduction hU c a₀ σ δ := h
  exact hm.congr (τ := σ') h' (HilbertRepresentation.exists_factor_of_mem_sup_involution H
    (C.wallLeviSign_mem_center hh ht Q hQ) (C.wallLeviSign_sq hh ht Q hQ)) f hf

/-- Induction of a prescribed coefficient yields the two adjacent limits
in a common universe chosen independently of the coefficient. -/
theorem exists_adjacentLimits_of_wallLeviLimit [ConnectedSpace G]
    {τ : HilbertRepresentation.{v,i} M} (hα : R.IsRealCartanRoot h α)
    (hR : R.IsConnectedRealPoints) (hΔ : R.IsPositiveSystem T Δ) (hs : IsSimpleRoot Δ β)
    (hβ : β ∉ S) (hd : R.IsDominant T Δ lam) (hz : R.rootPairing T lam β = 0)
    (hi : R.IsAnalyticallyIntegral T (lam - rho Δ)) (hr : R.IsRegularOnCompactRoots lam)
    (hτ : C.IsWallLeviLimit hh ht Q hQ S lam τ) :
    τ.IsUnitary ∧ ∃ ρ : Bool → HilbertRepresentation.{v,w} G,
      (Q.normalizedInduction τ 0).IsOrthogonalSumOf ρ ∧
      ∀ a : Bool, R.IsLimitOfDiscreteSeries T lam (if a then Δ else reversePositiveRoot Δ β) (ρ a) ∧
        R.IsFineLimit (ρ a) ∧ (ρ a).IsUnitary := by
  let : MeasurableSpace G := borel G
  let : BorelSpace G := ⟨rfl⟩
  obtain ⟨δ,hδ,hu,_,δ₁,δ₂,hsum,h₁,h₂,hf,hf'⟩ := C.exists_adjacentSum_of_regularOnCompactRoots.{u,v,w}
    hh hα ht Q hQ hR hΔ hs hβ hd hz hi hr
  obtain ⟨e,he⟩ := C.wallLeviLimit_isometricEquiv hh ht Q hQ hδ hτ
  have hsum' : IsAdjacentLimitSum (Q.normalizedInduction τ 0) δ₁ δ₂ :=
    HilbertRepresentation.IsOrthogonalSumOf.of_ambientIsometry hsum
      (Q.normalizedInductionCoeffEquiv 0 e he) (Q.normalizedInductionCoeffEquiv_intertwines 0 e he)
  refine ⟨hu.of_linearIsometryEquiv e he,exists_fineLimitSum_of_regularOnCompactRoots
    (fun a : Bool => if a then Δ else reversePositiveRoot Δ β) hsum' hr ?_⟩
  rintro (_|_)
  · exact ⟨h₂,hf'.2⟩
  · exact ⟨h₁,hf.2⟩
end RealCartanRootTriple
end RealReductiveGroup

namespace ParabolicPair
open RealReductiveGroup RealReductiveGroup.RealCartanRootTriple
attribute [local instance] connectedComponentNormal wallLeviExtension_normal
variable (Q : ParabolicPair R) (τ : HilbertRepresentation.{v,i} Q.zeroLeviSubgroup)

/-- The coefficient is a signed induction from a connected limit for an
inverse Cayley wall at which the parameter is regular on compact roots. -/
def HasCompactRegularWallLimit : Prop :=
  ∃ (h : LieSubalgebra ℝ R.lieAlgebra) (α : h →ₗ[ℝ] ℂ) (C : R.RealCartanRootTriple h α)
    (hh : R.IsThetaStableCartan h) (_ : R.IsRealCartanRoot h α)
    (ht : R.IsCompactCartan (C.inverseCayleyCartan hh.1))
    (hQ : Q.splitPart = (h.toSubmodule ⊓ R.pSpace).map R.lieAlgebra.toSubmodule.subtype)
    (_ : Fintype (Q.zeroLeviSubgroup ⧸ C.wallLeviExtension hh ht Q hQ))
    (S : Finset (C.inverseCayleyCartan hh.1 →ₗ[ℝ] ℂ)) (lam : C.inverseCayleyCartan hh.1 →ₗ[ℝ] ℂ),
    let β := C.inverseCayleyRoot hh.1
    let Δ := ((insert β S : Finset _) : Set _)
    R.IsPositiveSystem _ Δ ∧ IsSimpleRoot Δ β ∧ β ∉ S ∧ R.IsDominant _ Δ lam ∧
    R.rootPairing _ lam β = 0 ∧ R.IsAnalyticallyIntegral _ (lam - RealReductiveGroup.rho Δ) ∧
    R.IsRegularOnCompactRoots lam ∧ C.IsWallLeviLimit hh ht Q hQ S lam τ

variable [ConnectedSpace G]

theorem HasCompactRegularWallLimit.exists_fine_limits (hw : Q.HasCompactRegularWallLimit τ)
    (hR : R.IsConnectedRealPoints) : R.HasCompactCartan ∧ τ.IsUnitary ∧
    ∃ ρ : Bool → HilbertRepresentation.{v,w} G, (Q.normalizedInduction τ 0).IsOrthogonalSumOf ρ ∧
      ∀ a, R.IsFineLimit (ρ a) ∧ (ρ a).IsUnitary := by
  obtain ⟨h,α,C,hh,hα,ht,hQ,fin,S,lam,hΔ,hs,hβ,hd,hz,hi,hr,hτ⟩ := hw
  obtain ⟨hu,ρ,hρ,hf⟩ := C.exists_adjacentLimits_of_wallLeviLimit.{u,v,w,i} hh ht Q hQ hα hR
    hΔ hs hβ hd hz hi hr hτ
  exact ⟨⟨_,ht⟩,hu,ρ,hρ,fun a => (hf a).2⟩

theorem hasFineInductionSum_two_of_wallLimit (hw : Q.HasCompactRegularWallLimit τ)
    (hR : R.IsConnectedRealPoints) : Q.HasFineInductionSum τ 0 2 := by
  obtain ⟨ht,hu,ρ,hρ,hf⟩ := HasCompactRegularWallLimit.exists_fine_limits.{u,v,i,i} Q τ hw hR
  have hI := R.isInnerType_of_connectedSpace
  let e : Fin 2 ≃ Bool := (Fintype.equivFin Bool).symm
  exact Q.hasFineInductionSum_of_fineLimits τ 0 hI ht (Q.isUnitary_normalizedInduction τ 0 hI hu
    (fun _ => rfl)) (fun a => ρ (e a)) (hρ.reindex e) (fun a => hf (e a))

theorem hasCayleyDecomposition_of_wallLimit (hw : Q.HasCompactRegularWallLimit τ)
    (hR : R.IsConnectedRealPoints) : Q.HasCayleyDecomposition τ 0 :=
  (Q.hasCayleyDecomposition_iff_exists_fineInductionSum τ 0 hR).mpr
    ⟨2,Q.hasFineInductionSum_two_of_wallLimit τ hw hR⟩

end ParabolicPair
end Langlands.RealReductive
