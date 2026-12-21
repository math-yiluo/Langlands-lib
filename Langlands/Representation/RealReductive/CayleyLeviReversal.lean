import Langlands.Representation.RealReductive.CayleyOrthogonalReversal
import Langlands.Representation.RealReductive.CayleyInnerWall

/-! # Orthogonal wall reversal on the connected Levi -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Langlands.Archimedean Langlands.LinearLieGroup
open scoped Classical Langlands.RealReductive
namespace Langlands.RealReductive.RealReductiveGroup.RealCartanRootTriple
attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace
attribute [local instance] connectedComponentNormal wallLeviExtension_normal
universe u v w i j k l
variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] {R : RealReductiveGroup A G}
  {h : LieSubalgebra ℝ R.lieAlgebra} {α : h →ₗ[ℝ] ℂ}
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
local notation "Γ" => C.wallLeviConnectedPositiveRoots hh Q hQ S

private theorem image_reverse {X Y : Type*} [Neg X] [Neg Y] (f : X → Y)
    (U : Set X) (x : X) (hx : x ∈ U) (hi : Set.InjOn f U) (hn : f (-x) = -f x) :
    f '' (reversePositiveRoot U x) = reversePositiveRoot (f '' U) (f x) := by
  rw [reversePositiveRoot, reversePositiveRoot, Set.image_insert_eq, hn]
  congr 1
  ext y
  constructor
  · rintro ⟨z,⟨hz,hne⟩,rfl⟩
    exact ⟨⟨z,hz,rfl⟩,fun he => hne (hi hz hx he)⟩
  · rintro ⟨⟨z,hz,rfl⟩,hne⟩
    exact ⟨z,⟨hz,fun he => hne (congrArg f (show z = x from he))⟩,rfl⟩

theorem wallLeviConnectedPositiveRoots_eq_image :
    Γ = L '' (wallOrthogonalRoots S β : Set (T →ₗ[ℝ] ℂ)) := by
  rw [wallLeviConnectedPositiveRoots, wallLeviPositiveRoots, Finset.coe_image, Set.image_image]
  rfl

include ht in
/-- Reversing a positive root orthogonal to the wall commutes with
passing to the chamber on the connected Levi. -/
theorem wallLeviConnectedPositiveRoots_reverse (hα : R.IsRealCartanRoot h α)
    (hΔ : R.IsPositiveSystem T Δ) (hg : γ ∈ S)
    (ho : R.compactCartanCorootEvaluation β γ = 0) :
    C.wallLeviConnectedPositiveRoots hh Q hQ (reverseWallRoot S γ) =
      reversePositiveRoot Γ (L γ) := by
  have ho' : R.compactCartanCorootEvaluation β (-γ) = 0 := by rw [map_neg, ho, neg_zero]
  have hr : (wallOrthogonalRoots (reverseWallRoot S γ) β : Set (T →ₗ[ℝ] ℂ)) =
      reversePositiveRoot (wallOrthogonalRoots S β) γ := by
    ext x
    simp only [wallOrthogonalRoots, reverseWallRoot, reversePositiveRoot, Finset.mem_coe,
      Finset.mem_filter, Finset.mem_insert, Finset.mem_erase, Set.mem_insert_iff,
      Set.mem_sdiff, Set.mem_singleton_iff]
    grind
  rw [wallLeviConnectedPositiveRoots_eq_image, wallLeviConnectedPositiveRoots_eq_image, hr]
  apply image_reverse _ _ _ (Finset.mem_filter.mpr ⟨hg,ho⟩)
  · have hsub : (wallOrthogonalRoots S β : Set (T →ₗ[ℝ] ℂ)) ⊆
        {x | x (C.inverseCayleyNormal hh.1) = 0} := fun x hx =>
      ((C.mem_wallOrthogonalRoots_iff hh ht hΔ (C.corootGenerator_inverseCayleyRoot hh ht) x).mp hx).2
    intro x hx y hy he
    apply C.wallLeviForm_injOn hh hα ht Q hQ (hsub hx) (hsub hy)
    exact (Q.zeroLevi.identityComponentCartanFormEquiv (Q.zeroLeviCartan zeroLeviLieAlgebra h)).injective he
  · simp only [wallLeviConnectedParameter, map_neg]

variable [ConnectedSpace G] (P : ParabolicPair R) (hle : Q.splitPart ≤ P.splitPart)
  (σ : HilbertRepresentation.{v,w} P.zeroLeviSubgroup) (ν : P.ComplexDual)
  (τ : HilbertRepresentation.{v,k} (Q.zeroLeviParabolic P hle).componentPair.zeroLeviSubgroup)
local notation "B" => Q.zeroLeviParabolic P hle
local notation "σ₀" => Q.zeroLeviParabolicCoefficient P hle σ
local notation "ν₀" => Q.zeroLeviParabolicInnerParameter P hle ν
local notation "m" => C.innerWallSign hh ht Q hQ B
local notation "I₀" => ParabolicPair.normalizedInduction (ParabolicPair.componentPair B) τ ν₀

local notation "S₂" => fun a : Bool => cond a S (reverseWallRoot S γ)
/-- The four choices of chamber, with the inner sign first and the
outer sign second. Each `true` keeps the original positive root. -/
def twoWallChamber {V : Type*} [Neg V] (U : Finset V) (outer inner : V)
    (p : Σ _ : Bool, Bool) : Set V :=
  let Φ := ((insert outer (cond p.1 U (reverseWallRoot U inner)) : Finset V) : Set V)
  if p.2 then Φ else reversePositiveRoot Φ outer

/-- A signed inner adjacent pair at an orthogonal singular simple root
induces four labelled limits at the common parameter. -/
theorem exists_fourLimits_of_innerPair (hα : R.IsRealCartanRoot h α)
    (hR : R.IsConnectedRealPoints) (hu : σ.IsUnitary) (hν : ∀ X, (ν X).re = 0)
    (hclosed : ∀ ξ ∈ P.positiveRoots, 0 ≤ ξ (Submodule.inclusion hle Q.regularElement))
    (hz : ∀ X, ν (Submodule.inclusion hle X) = 0)
    (hm : (B).IsComponentExtensionInduction σ₀ τ hU m (c).property (wallResidualSign S β lam))
    (hw : R.IsCompactRegularWall S β lam) (hg : γ ∈ S) (hs : IsSimpleRoot Δ γ)
    (ho : R.compactCartanCorootEvaluation β γ = 0) (hz' : R.rootPairing T lam γ = 0)
    {δ₁ δ₂ : HilbertRepresentation.{v,i} H} (hp : IsAdjacentLimitSum I₀ δ₁ δ₂)
    (hu₁ : δ₁.IsUnitary) (hu₂ : δ₂.IsUnitary)
    (h₁ : (D).IsLimitOfDiscreteSeries t₁ (L lam) Γ δ₁)
    (h₂ : (D).IsLimitOfDiscreteSeries t₁ (L lam) (reversePositiveRoot Γ (L γ)) δ₂) :
    ∃ ρ : (Σ _ : Bool, Bool) → HilbertRepresentation.{v,l} G,
      (P.normalizedInduction σ ν).IsOrthogonalSumOf ρ ∧
      ∀ p, R.IsLimitOfDiscreteSeries T lam (twoWallChamber S β γ p) (ρ p) ∧
        R.IsFineLimit (ρ p) ∧ (ρ p).IsUnitary := by
  refine C.exists_adjacentSum_of_innerInduction hh ht Q hQ P hle σ ν τ
    (δ := fun a : Bool => if a then δ₁ else δ₂) (S₂) (fun _ => lam) hα hR hu hν hclosed hz hm hp ?_
  rintro (_|_)
  · have hsign := wallResidualSign_reverseWallRoot (lam := lam) ht hw.1 hw.2.2.1 hg ho
    rw [← C.wallLeviConnectedPositiveRoots_reverse hh ht Q hQ hα hw.1 hg ho] at h₂
    obtain ⟨hΔ,hb,hn,hd,hz₁,hi,hr⟩ := hw.reverse ht hg hs ho hz'
    exact ⟨hΔ,hb,hn,hd,hz₁,hi,hr,hsign,hu₂,h₂⟩
  · obtain ⟨hΔ,hb,hn,hd,hz₁,hi,hr⟩ := hw
    exact ⟨hΔ,hb,hn,hd,hz₁,hi,hr,rfl,hu₁,h₁⟩

end Langlands.RealReductive.RealReductiveGroup.RealCartanRootTriple
