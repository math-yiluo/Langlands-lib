import Langlands.Representation.RealReductive.CompactRegularSingularRoots
import Langlands.Representation.RealReductive.CayleyLeviReversal

/-! # Lifting all dominant chambers through a compact-regular wall -/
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

section Chambers
variable {t : LieSubalgebra ℝ R.lieAlgebra} {lam : t →ₗ[ℝ] ℂ}
  {Δ Γ : Set (t →ₗ[ℝ] ℂ)}

/-- When the parameter is dominant for both systems, every discrepancy
is a singular root. -/
theorem IsDominant.singular_of_notMem (hd : R.IsDominant t Δ lam)
    (ht : R.IsCompactCartan t) (hΔ : R.IsPositiveSystem t Δ)
    (hΓ : R.IsPositiveSystem t Γ) (hd' : R.IsDominant t Γ lam)
    {x : t →ₗ[ℝ] ℂ} (hx : x ∈ Δ) (hn : x ∉ Γ) :
    -x ∈ Γ ∧ R.rootPairing t lam x = 0 := by
  have hp := (R.mem_or_neg_mem_of_isPositiveSystem ht hΓ
    (IsPositiveSystem.isRoot R _ hΔ hx)).resolve_left hn
  refine ⟨hp, le_antisymm ?_ (hd x hx)⟩
  have h := hd' _ hp
  rw [R.rootPairing_eq_im_apply_corootVector t ht.1, LinearMap.neg_apply, Complex.neg_im,
    ← R.rootPairing_eq_im_apply_corootVector t ht.1, neg_nonneg] at h
  exact h

/-- A nonempty family of dominant chambers closed under reversing any
positive singular root contains all chambers for this parameter. -/
theorem dominantChambers_of_closed_under_reversal (ht : R.IsCompactCartan t)
    (p : Set (t →ₗ[ℝ] ℂ) → Prop) (hp : ∃ Φ, p Φ)
    (hgood : ∀ Φ, p Φ → R.IsPositiveSystem t Φ ∧ R.IsDominant t Φ lam)
    (hrev : ∀ Φ, p Φ → ∀ x ∈ R.positiveSingularSystem lam Φ, p (reversePositiveRoot Φ x))
    (hΓ : R.IsPositiveSystem t Γ) (hd' : R.IsDominant t Γ lam) : p Γ := by
  let q (n : ℕ) := ∃ Φ, p Φ ∧ (Φ \ Γ).ncard = n
  have hq : ∃ n, q n := by
    obtain ⟨Φ,hΦ⟩ := hp
    exact ⟨_,Φ,hΦ,rfl⟩
  obtain ⟨Φ,hΦ,he⟩ := Nat.find_spec hq
  obtain ⟨hs,hd⟩ := hgood Φ hΦ
  have hsub : Φ ⊆ Γ := by
    intro x hx
    by_contra hn
    obtain ⟨hx',hz⟩ := hd.singular_of_notMem ht hs hΓ hd' hx hn
    have hss : reversePositiveRoot Φ x \ Γ ⊂ Φ \ Γ := by
      constructor
      · rintro y ⟨h,h'⟩
        rcases h with rfl | h
        · exact (h' hx').elim
        · exact ⟨h.1,h'⟩
      · intro h
        have hmem := (h (show x ∈ Φ \ Γ from ⟨hx,hn⟩)).1
        rcases hmem with e | h
        · exact hn (e.symm ▸ hx')
        · exact h.2 rfl
    have hf : (Φ \ Γ).Finite := (compactCartanCharacterData R t ht).2.2.1.subset
      (fun _ h => IsPositiveSystem.isRoot R _ hs h.1)
    have hlt := Set.ncard_lt_ncard hss hf
    rw [he] at hlt
    exact Nat.find_min hq hlt ⟨_,hrev Φ hΦ x ⟨hx,hz⟩,rfl⟩
  have heq : Φ = Γ := by
    refine Set.Subset.antisymm hsub ?_
    intro x hx
    rcases R.mem_or_neg_mem_of_isPositiveSystem ht hs (IsPositiveSystem.isRoot R _ hΓ hx) with h | h
    · exact h
    · have hn := hsub h
      obtain ⟨X,_,rfl⟩ := hΓ
      have hz := hn.2
      rw [LinearMap.neg_apply, Complex.neg_im, neg_pos] at hz
      exact (hz.not_ge hx.2.le).elim
  exact heq ▸ hΦ
end Chambers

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
local notation "Γ" => C.wallLeviConnectedPositiveRoots hh Q hQ S
local notation "hB" => Q.zeroLeviCartan_isCompactCartan zeroLeviLieAlgebra hh hQ
local notation "hg" => C.corootGenerator_inverseCayleyRoot hh ht

/-- A dominant chamber on the connected Levi lifted through a specified
wall at a fixed value of the residual sign. -/
def HasSignedWallLift (lam : T →ₗ[ℝ] ℂ) (b : ℂ) (Φ : Set (t₁ →ₗ[ℝ] ℂ)) : Prop :=
  ∃ U : Finset (T →ₗ[ℝ] ℂ), R.IsCompactRegularWall U β lam ∧
    wallResidualSign U β lam = b ∧ C.wallLeviConnectedPositiveRoots hh Q hQ U = Φ

variable [ConnectedSpace G]
include ht in
/-- Lift an arbitrary chamber of the connected Levi dominant for the
restricted parameter, keeping the original outer sign. -/
theorem hasSignedWallLift_of_dominant (hα : R.IsRealCartanRoot h α)
    (hw : R.IsCompactRegularWall S β lam) {Φ : Set (t₁ →ₗ[ℝ] ℂ)}
    (hp : (D).IsPositiveSystem t₁ Φ) (hd : (D).IsDominant t₁ Φ (L lam)) :
    C.HasSignedWallLift hh Q hQ lam (wallResidualSign S β lam) Φ := by
  refine dominantChambers_of_closed_under_reversal
    (Q.zeroLevi.isCompactCartan_identityComponentCartanSubalgebra hB) _
    ⟨_,S,hw,rfl,rfl⟩ ?_ ?_ hp hd
  · rintro _ ⟨U,⟨hΔ,_,_,hd₀,_⟩,_,rfl⟩
    exact ⟨Q.zeroLevi.isPositiveSystem_identityComponentCartanFormEquiv
      (C.wallLeviPositiveRoots_isPositiveSystem hh hα ht Q hQ hΔ hg),
      Q.zeroLevi.isDominant_identityComponentCartanFormEquiv (And.left hB)
        (C.isDominant_wallLeviForm hh hα ht Q hQ hΔ hg hd₀)⟩
  · rintro _ ⟨U,hU₀,hb,rfl⟩ x ⟨hx,hz⟩
    rw [C.wallLeviConnectedPositiveRoots_eq_image] at hx
    obtain ⟨y,hy,rfl⟩ := hx
    obtain ⟨hy',hn⟩ := (C.mem_wallOrthogonalRoots_iff hh ht hU₀.1 hg y).mp hy
    obtain ⟨hy₀,ho⟩ := Finset.mem_filter.mp hy
    unfold wallLeviConnectedParameter at hz
    rw [Q.zeroLevi.rootPairing_identityComponentCartanFormEquiv _ (And.left hB),
      C.rootPairing_wallLeviForm hh hα ht Q hQ lam hn] at hz
    have hs := hU₀.2.2.2.2.2.2.simple ht hU₀.1 hU₀.2.2.2.1 (α := y) ⟨hy',hz⟩
    exact ⟨reverseWallRoot U y,hU₀.reverse ht hy₀ hs ho hz,
      (wallResidualSign_reverseWallRoot ht hU₀.1 hU₀.2.2.1 hy₀ ho).trans hb,
      C.wallLeviConnectedPositiveRoots_reverse hh ht Q hQ hα hU₀.1 hy₀ ho⟩

end RealCartanRootTriple
end Langlands.RealReductive.RealReductiveGroup
