import Langlands.Representation.RealReductive.FullSliceCharacterSum
import Langlands.Representation.RealReductive.CayleyOnePairCharacter

/-! # The two adjacent limits as an orthogonal Hilbert sum -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Langlands.Archimedean Langlands.LinearLieGroup MeasureTheory
open scoped Classical ContDiff Manifold Topology
namespace Langlands.RealReductive.RealReductiveGroup
attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace
universe u v w i
variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] {R : RealReductiveGroup A G} {h t : LieSubalgebra ℝ R.lieAlgebra}
  [ConnectedSpace G] {δ₁ δ₂ : HilbertRepresentation.{v,w} G}

/-- A nondegenerate Hilbert limit for a connected group is topologically irreducible. -/
theorem IsLimitOfDiscreteSeries.isIrreducible_of_nondegenerate
    {lam : t →ₗ[ℝ] ℂ} {Δ : Set (t →ₗ[ℝ] ℂ)} (hl : R.IsLimitOfDiscreteSeries t lam Δ δ₁)
    (hn : R.IsNondegenerateParameter t lam Δ) : δ₁.IsIrreducible := by
  let := R.t2Space
  let := R.secondCountableTopology
  exact (isTopologicallyIrreducibleLC_iff_isIrreducibleGKModule (π := δ₁.toFrechet)
    (R.isAdmissibleLC_of_isLimitOfDiscreteSeries hl)
    (isHarishChandraModuleOf_harishChandra R δ₁.toFrechet)).mpr
      (connectedNondegenerateLimitIrreducible A G R t lam Δ δ₁ hl hn)

/-- The induction has the two specified limits as orthogonal summands, with
the first limit indexed by `true` and the second by `false`. -/
def IsAdjacentLimitSum (π : HilbertRepresentation.{v,i} G)
    (δ₁ δ₂ : HilbertRepresentation.{v,w} G) : Prop :=
  π.IsOrthogonalSumOf (fun a : Bool => if a then δ₁ else δ₂)

variable [MeasurableSpace G] [BorelSpace G]

set_option maxHeartbeats 650000 in
theorem isAdjacentLimitSum_of_character_identity (Q : ParabolicPair R)
    {δ : HilbertRepresentation.{v,i} Q.zeroLeviSubgroup} {μ : Measure R.zeroGroup} [μ.IsHaarMeasure]
    {Θ Θ₁ Θ₂ : R.zeroGroup → ℂ} {lam : t →ₗ[ℝ] ℂ} {Δ₁ Δ₂ : Set (t →ₗ[ℝ] ℂ)}
    (hR : R.IsConnectedRealPoints) (hd : Q.IsBasicData δ 0)
    (h₁ : R.IsLimitOfDiscreteSeries t lam Δ₁ δ₁) (h₂ : R.IsLimitOfDiscreteSeries t lam Δ₂ δ₂)
    (hn₁ : R.IsNondegenerateParameter t lam Δ₁) (hn₂ : R.IsNondegenerateParameter t lam Δ₂)
    (hu₁ : δ₁.IsUnitary) (hu₂ : δ₂.IsUnitary)
    (hΘ : IsRegularCharacterFunction (R := R) (Q.normalizedInduction δ 0) 1 μ Θ)
    (hΘ₁ : IsRegularCharacterFunction (R := R) δ₁ 1 μ Θ₁)
    (hΘ₂ : IsRegularCharacterFunction (R := R) δ₂ 1 μ Θ₂)
    (he : ∀ g : R.zeroGroup, R.IsRegular (g : G) → Θ g = Θ₁ g + Θ₂ g) :
    IsAdjacentLimitSum (Q.normalizedInduction δ 0) δ₁ δ₂ := by
  refine Q.isOrthogonalSumOf_of_regularCharacterSum (μ := μ) hR
    (R.zeroGroup_eq_top_of_isCompactCartan h₁.1) (R.lieSplitComponent_eq_bot_of_isCompactCartan h₁.1)
    hd.isIrreducible hd.isUnitary (fun _ => rfl) ?_ ?_ ?_
  · exact fun a => by cases a <;> [exact hu₂; exact hu₁]
  · rintro (_|_)
    · exact h₂.isIrreducible_of_nondegenerate hn₂
    · exact h₁.isIrreducible_of_nondegenerate hn₁
  · refine ⟨Θ, (fun a : Bool => if a then Θ₁ else Θ₂), hΘ, ?_, ?_⟩
    · rintro (_|_)
      · exact hΘ₂
      · exact hΘ₁
    · intro g hg
      simp [he g hg]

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

open private eq_on_regular_of_adjacent from Langlands.Representation.RealReductive.CayleyOnePairCharacter

include hg hα in
set_option maxHeartbeats 2300000 in
/-- The decomposition holds for any given basic discrete series satisfying the
wall prescription, including its action by the coroot sign. -/
theorem isAdjacentLimitSum_of_wallLeviSeries [Fintype (M ⧸ U)]
    {μM : Measure Q.zeroLevi.zeroGroup} [μM.IsHaarMeasure] {δ : HilbertRepresentation.{v,i} M}
    (hR : R.IsConnectedRealPoints) (hβ : β ∉ S) (hn : -β ∉ S)
    (h₁ : R.IsLimitOfDiscreteSeries k lam Δ₁ δ₁) (h₂ : R.IsLimitOfDiscreteSeries k lam Δ₂ δ₂)
    (hn₁ : R.IsNondegenerateParameter k lam Δ₁) (hn₂ : R.IsNondegenerateParameter k lam Δ₂)
    (hu₁ : δ₁.IsUnitary) (hu₂ : δ₂.IsUnitary) (hp : R.IsSingularOnlyAt lam β)
    (hw : P.IsWallLeviSeries hh ht Q hQ μM S β lam δ)
    (hd : Q.IsBasicData δ 0) (hi : Q.zeroLevi.IsIrreducibleDiscreteSeries δ) :
    IsAdjacentLimitSum (Q.normalizedInduction δ 0) δ₁ δ₂ := by
  let := R.locallyCompactSpace_zeroGroup
  let μ : Measure R.zeroGroup := Measure.haar
  have h₀ := R.zeroGroup_eq_top_of_isCompactCartan ht
  obtain ⟨Θ, hΘ⟩ := Q.exists_regularCharacter_basic_zero_of_fullSlice hR h₀ hd μ
  obtain ⟨Θ₁, hΘ₁⟩ := h₁.exists_regularCharacter_of_nondegenerate hn₁ μ
  obtain ⟨Θ₂, hΘ₂⟩ := h₂.exists_regularCharacter_of_nondegenerate hn₂ μ
  refine isAdjacentLimitSum_of_character_identity Q hR hd h₁ h₂ hn₁ hn₂ hu₁ hu₂ hΘ hΘ₁ hΘ₂ ?_
  have hv := P.hasAdjacentWallValues_of_wallLeviSeries hh hα ht Q hQ hg hd μM hi μ
    hR hβ hn h₁ h₂ hw hΘ hΘ₁ hΘ₂
  have htwo := P.hasTwoCartanVanishing_of_adjacent hh hα ht Q hQ hg hR h₁ h₂ hn₁ hn₂ hu₁ hu₂
    hw hd hi hΘ hΘ₁ hΘ₂ hv
  have ha := IsPositiveSystem.isRoot R k h₁.2.2.1 (show β ∈ Δ₁ from Finset.mem_insert_self _ _)
  have hI := Q.zeroLevi_isInnerType (Q.leviGroup_isInnerType adjointTorusCentralizerStatement
    R.isInnerType_of_connectedSpace)
  obtain ⟨Θδ, hΘδ⟩ := exists_regularCharacter_of_discreteSeries_fullSlice hI
    Q.zeroLevi_zeroGroup_eq_top μM hi
  have hs := hasEqualRankCartanSupport_of_induction hR h₀ hh Q hQ hd hΘδ hΘ
  exact eq_on_regular_of_adjacent ht hh (P.splitRank_eq_one_of_inverse_compact hh ht)
    (P.isCompactPartKernel_of_generator hh hα ht ha hg) hR hβ hn h₁ h₂ hp hΘ hΘ₁ hΘ₂ hs hv.1 htwo

include hg hα in
set_option maxHeartbeats 1500000 in
/-- With a single singular pair, the two adjacent unitary nondegenerate limits
form the entire normalized induction from the corresponding wall series. -/
theorem exists_wallLeviSeries_isAdjacentLimitSum [Fintype (M ⧸ U)]
    (μM : Measure Q.zeroLevi.zeroGroup) [μM.IsHaarMeasure]
    (hR : R.IsConnectedRealPoints) (hβ : β ∉ S) (hn : -β ∉ S)
    (h₁ : R.IsLimitOfDiscreteSeries k lam Δ₁ δ₁) (h₂ : R.IsLimitOfDiscreteSeries k lam Δ₂ δ₂)
    (hn₁ : R.IsNondegenerateParameter k lam Δ₁) (hn₂ : R.IsNondegenerateParameter k lam Δ₂)
    (hu₁ : δ₁.IsUnitary) (hu₂ : δ₂.IsUnitary) (hp : R.IsSingularOnlyAt lam β) :
    ∃ δ : HilbertRepresentation.{v,i} M,
      P.IsWallLeviSeries hh ht Q hQ μM S β lam δ ∧ Q.IsBasicData δ 0 ∧
      Q.zeroLevi.IsIrreducibleDiscreteSeries δ ∧
      IsAdjacentLimitSum (Q.normalizedInduction δ 0) δ₁ δ₂ := by
  let := R.locallyCompactSpace_zeroGroup
  obtain ⟨δ, Θ, Θ₁, Θ₂, hw, hd, hi, hΘ, hΘ₁, hΘ₂, he⟩ :=
    P.exists_wallLeviSeries_character_identity.{u,v,w,i} hh hα ht Q hQ hg μM Measure.haar hR
      hβ hn h₁ h₂ hn₁ hn₂ hu₁ hu₂ hp
  exact ⟨δ, hw, hd, hi, isAdjacentLimitSum_of_character_identity Q hR hd h₁ h₂ hn₁ hn₂ hu₁ hu₂
    hΘ hΘ₁ hΘ₂ he⟩

end RealCartanRootTriple
end Langlands.RealReductive.RealReductiveGroup
