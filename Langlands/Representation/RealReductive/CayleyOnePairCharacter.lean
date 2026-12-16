import Langlands.Representation.RealReductive.CompactInverseCayleyConjugation
import Langlands.Representation.RealReductive.CayleyCartanSupport

/-! # The adjacent character identity for one singular pair -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Langlands.Archimedean Langlands.LinearLieGroup MeasureTheory Filter
open scoped Classical ContDiff Manifold Topology
namespace Langlands.RealReductive.RealReductiveGroup
attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace
universe u v w i
variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] {R : RealReductiveGroup A G} {b h t : LieSubalgebra ℝ R.lieAlgebra}

/-- All singular roots of `lam` belong to the indicated pair. -/
def IsSingularOnlyAt (R : RealReductiveGroup A G) {t : LieSubalgebra ℝ R.lieAlgebra}
    (lam β : t →ₗ[ℝ] ℂ) : Prop :=
  ∀ γ, R.IsRoot t γ → R.rootPairing t lam γ = 0 → γ = β ∨ γ = -β

theorem IsSingularOnlyAt.onePair [ConnectedSpace G] {lam β : t →ₗ[ℝ] ℂ} (hs : R.IsSingularOnlyAt lam β)
    (ht : R.IsCompactCartan t) (hl : R.IsHarishChandraParameter t lam) :
    HasRealCorootValuesOnePair (R.complexCartanForm lam) := by
  refine R.hasRealCorootValuesOnePair_compact ht (IsHarishChandraParameter.re_eq_zero R ht hl) ?_
  intro γ η hγ hη hg he
  rcases hs γ hγ hg with e|e <;> rcases hs η hη he with f|f <;> simp [e, f]

theorem IsSingularOnlyAt.regular_on_kernel {lam β : t →ₗ[ℝ] ℂ} (hs : R.IsSingularOnlyAt lam β)
    (ht : R.IsCompactCartan t) (hβ : R.IsRoot t β) {N : t}
    (hg : R.compactCartanCorootGenerator β = N) :
    ∀ γ, R.IsRoot t γ → γ N = 0 → R.rootPairing t lam γ ≠ 0 := by
  intro γ hγ hz he
  have hn : β N ≠ 0 := by rw [← hg, R.compactCartanCorootGenerator_value ht hβ]; simp
  rcases hs γ hγ he with rfl | h
  · exact hn hz
  · exact hn (by simpa [h] using hz)

variable [ConnectedSpace G] [MeasurableSpace G] [BorelSpace G]
  {μ : Measure R.zeroGroup} [μ.IsHaarMeasure] {Θ Θ₁ Θ₂ : R.zeroGroup → ℂ}
  {δ₁ δ₂ : HilbertRepresentation.{v,w} G}

set_option maxHeartbeats 1600000 in
private theorem eq_on_regular_of_adjacent (ht : R.IsCompactCartan t)
    {S : Finset (t →ₗ[ℝ] ℂ)} {β lam : t →ₗ[ℝ] ℂ} {π : HilbertRepresentation.{v,i} G}
    (hh : R.IsThetaStableCartan h) (hr : R.splitRank h = 1) (hf : R.IsCompactPartKernel h β)
    (hR : R.IsConnectedRealPoints) (hβ : β ∉ S) (hn : -β ∉ S)
    (h₁ : R.IsLimitOfDiscreteSeries t lam ((insert β S : Finset _) : Set _) δ₁)
    (h₂ : R.IsLimitOfDiscreteSeries t lam ((insert (-β) S : Finset _) : Set _) δ₂)
    (hp : R.IsSingularOnlyAt lam β)
    (hΘ : IsRegularCharacterFunction (R := R) π 1 μ Θ)
    (hΘ₁ : IsRegularCharacterFunction (R := R) δ₁ 1 μ Θ₁)
    (hΘ₂ : IsRegularCharacterFunction (R := R) δ₂ 1 μ Θ₂)
    (hs : R.HasEqualRankCartanSupport h Θ)
    (hc : ∀ g : R.zeroGroup, (g : G) ∈ R.compactCartanSubgroup t → R.IsRegular (g : G) →
      Θ g = 0 ∧ Θ₁ g + Θ₂ g = 0)
    (hv : let e := (R.fullSliceEquiv (R.zeroGroup_eq_top_of_isCompactCartan ht)).symm
      R.HasTwoCartanVanishing t h (R.compactCartanCentralCharacter ht h₁.2.2.1 lam)
        (Θ ∘ e - Θ₁ ∘ e - Θ₂ ∘ e)) (g : R.zeroGroup) (hg : R.IsRegular (g : G)) :
    Θ g = Θ₁ g + Θ₂ g := by
  obtain ⟨hx,hm,hi,hv₁,hv₂⟩ := hv
  apply sub_eq_zero.mp
  rw [← sub_sub]
  refine eq_zero_of_one_pair_of_weylMatching ht h₁.2.2.1 (hp.onePair ht h₁.2.1)
    hx hm hi hv₁ ?_ (g : G) hg
  intro b hb α ha P hk _ _ _
  refine P.vanishesOnRegularCartan_of_common_inverse hb ha hk ht hi ?_
  intro c hc' γ hγ T he
  by_cases hcon : ∃ x : G, R.conjSubalgebra x c = h
  · obtain ⟨x, hx'⟩ := hcon
    exact hv₂.of_conj hi hx'
  subst t
  exact T.vanishesOnRegularCartan_of_not_conj hc' hγ ht hh hr hf hcon hR hβ hn h₁ h₂
    hΘ hΘ₁ hΘ₂ hs hc

namespace RealCartanRootTriple
attribute [local instance] connectedComponentNormal wallLeviExtension_normal
variable {α : h →ₗ[ℝ] ℂ} (P : R.RealCartanRootTriple h α)
  (hh : R.IsThetaStableCartan h) (hα : R.IsRealCartanRoot h α)
  (ht : R.IsCompactCartan (P.inverseCayleyCartan hh.1)) (Q : ParabolicPair R)
  (hQ : Q.splitPart = (h.toSubmodule ⊓ R.pSpace).map R.lieAlgebra.toSubmodule.subtype)
local notation "k" => P.inverseCayleyCartan (And.left hh)
variable {S : Finset ((P.inverseCayleyCartan hh.1) →ₗ[ℝ] ℂ)}
  {β lam : (P.inverseCayleyCartan hh.1) →ₗ[ℝ] ℂ}
  (hg : R.compactCartanCorootGenerator β = P.inverseCayleyNormal hh.1)
local notation "Δ₁" => ((insert β S : Finset _) : Set (k →ₗ[ℝ] ℂ))
local notation "Δ₂" => ((insert (-β) S : Finset _) : Set (k →ₗ[ℝ] ℂ))
local notation "M" => Q.zeroLeviSubgroup
local notation "U" => P.wallLeviExtension hh ht Q hQ

include hg hα in
set_option maxHeartbeats 2600000 in
/-- With only one singular pair the Cayley induction has regular character
exactly the sum of the two adjacent nondegenerate unitary limits. -/
theorem exists_wallLeviSeries_character_identity [Fintype (M ⧸ U)]
    (μM : Measure Q.zeroLevi.zeroGroup) [μM.IsHaarMeasure]
    (μ : Measure R.zeroGroup) [μ.IsHaarMeasure]
    (hR : R.IsConnectedRealPoints) (hβ : β ∉ S) (hn : -β ∉ S)
    (h₁ : R.IsLimitOfDiscreteSeries k lam Δ₁ δ₁) (h₂ : R.IsLimitOfDiscreteSeries k lam Δ₂ δ₂)
    (hn₁ : R.IsNondegenerateParameter k lam Δ₁) (hn₂ : R.IsNondegenerateParameter k lam Δ₂)
    (hu₁ : δ₁.IsUnitary) (hu₂ : δ₂.IsUnitary) (hp : R.IsSingularOnlyAt lam β) :
    ∃ (δ : HilbertRepresentation.{v,i} M) (Θ Θ₁ Θ₂ : R.zeroGroup → ℂ),
      P.IsWallLeviSeries hh ht Q hQ μM S β lam δ ∧ Q.IsBasicData δ 0 ∧
      Q.zeroLevi.IsIrreducibleDiscreteSeries δ ∧
      IsRegularCharacterFunction (R := R) (Q.normalizedInduction δ 0) 1 μ Θ ∧
      IsRegularCharacterFunction (R := R) δ₁ 1 μ Θ₁ ∧
      IsRegularCharacterFunction (R := R) δ₂ 1 μ Θ₂ ∧
      ∀ g : R.zeroGroup, R.IsRegular (g : G) → Θ g = Θ₁ g + Θ₂ g := by
  have ha := IsPositiveSystem.isRoot R k h₁.2.2.1 (show β ∈ Δ₁ from Finset.mem_insert_self _ _)
  obtain ⟨δ,hw,hw₁,hw₂,hδ,hd,hirr,hΘ,hΘ₁,hΘ₂,hv⟩ :=
    P.exists_wallLeviSeries_with_adjacent_characters.{u,v,w,i} hh hα ht Q hQ hg μM μ hR hβ hn
      h₁ h₂ hn₁ hn₂ (hp.regular_on_kernel ht ha hg)
  refine ⟨δ,hw,hw₁,hw₂,hδ,hd,hirr,hΘ,hΘ₁,hΘ₂,?_⟩
  have hI := Q.zeroLevi_isInnerType (Q.leviGroup_isInnerType adjointTorusCentralizerStatement
    R.isInnerType_of_connectedSpace)
  obtain ⟨Θδ,hΘδ⟩ := exists_regularCharacter_of_discreteSeries_fullSlice hI
    Q.zeroLevi_zeroGroup_eq_top μM hirr
  have hs := hasEqualRankCartanSupport_of_induction hR (R.zeroGroup_eq_top_of_isCompactCartan ht)
    hh Q hQ hd hΘδ hΘ
  have htwo := P.hasTwoCartanVanishing_of_adjacent hh hα ht Q hQ hg hR h₁ h₂ hn₁ hn₂ hu₁ hu₂
    hδ hd hirr hΘ hΘ₁ hΘ₂ hv
  exact eq_on_regular_of_adjacent ht hh (P.splitRank_eq_one_of_inverse_compact hh ht)
    (P.isCompactPartKernel_of_generator hh hα ht ha hg) hR hβ hn h₁ h₂ hp hΘ hΘ₁ hΘ₂ hs hv.1 htwo

end RealCartanRootTriple
end Langlands.RealReductive.RealReductiveGroup
