import Langlands.Representation.RealReductive.CayleyOnePairSum
import Langlands.Representation.RealReductive.CompactRootWallChambers
import Langlands.Representation.RealReductive.CuspidalWeylProducts
import Langlands.Representation.RealReductive.NondegenerateLimitExistenceProof
import Langlands.Representation.RealReductive.CompactCartanShiftCasimir

/-! # Realizing the adjacent limits at a single noncompact singular pair -/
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
  {lam β : t →ₗ[ℝ] ℂ}

/-- The roots strictly positive on the parameter, before choosing signs on the walls. -/
def strictParameterRoots (ht : R.IsCompactCartan t) (lam : t →ₗ[ℝ] ℂ) : Finset (t →ₗ[ℝ] ℂ) :=
  R.compactCartanPositiveFinset ht (R.corootVector t lam)

theorem mem_strictParameterRoots (ht : R.IsCompactCartan t) {γ : t →ₗ[ℝ] ℂ} :
    γ ∈ strictParameterRoots ht lam ↔ R.IsRoot t γ ∧ 0 < R.rootPairing t lam γ := by
  change γ ∈ (strictParameterRoots ht lam : Set _) ↔ _
  rw [strictParameterRoots, R.coe_compactCartanPositiveFinset,
    R.rootPairing_eq_im_apply_corootVector t ht.1]
  rfl

theorem IsSingularOnlyAt.neg (hp : R.IsSingularOnlyAt lam β) : R.IsSingularOnlyAt lam (-β) := by
  intro γ hγ hz
  rw [neg_neg]
  exact (hp γ hγ hz).symm

theorem IsSingularOnlyAt.isGenericCompactRootWall (hp : R.IsSingularOnlyAt lam β)
    (ht : R.IsCompactCartan t) (hβ : R.IsRoot t β) (hz : R.rootPairing t lam β = 0) :
    R.IsGenericCompactRootWall β (R.corootVector t lam) := by
  rw [R.rootPairing_eq_im_apply_corootVector t ht.1] at hz
  refine ⟨Complex.ext ((compactCartanRootNegation R t ht β hβ).1 _) hz, ?_⟩
  intro γ hγ h₁ h₂ he
  exact not_or.mpr ⟨h₁,h₂⟩ (hp γ hγ (by
    rw [R.rootPairing_eq_im_apply_corootVector t ht.1, he, Complex.zero_im]))

theorem IsSingularOnlyAt.nondegenerate (hp : R.IsSingularOnlyAt lam β)
    (ht : R.IsCompactCartan t) (hn : ¬R.IsCompactRoot t β) (Δ : Set (t →ₗ[ℝ] ℂ)) :
    R.IsNondegenerateParameter t lam Δ := by
  intro γ _ hc hz
  rcases hp γ hc.1 hz with rfl | rfl
  · exact hn hc
  · exact hn ((R.isCompactRoot_neg_iff ht β).mp hc)

variable [ConnectedSpace G]

/-- The strict signs together with `β` are a dominant chamber for `lam`.
Changing the positive system preserves the shifted integrality condition. -/
theorem IsSingularOnlyAt.exists_unitary_limit (hp : R.IsSingularOnlyAt lam β)
    (ht : R.IsCompactCartan t) (hl : R.IsHarishChandraParameter t lam)
    (hβ : R.IsRoot t β) (hn : ¬R.IsCompactRoot t β) (hz : R.rootPairing t lam β = 0) :
    ∃ δ : HilbertRepresentation.{v,w} G, δ.IsUnitary ∧
      R.IsLimitOfDiscreteSeries t lam ((insert β (strictParameterRoots ht lam) : Finset _) : Set _) δ := by
  let Δ : Set (t →ₗ[ℝ] ℂ) := ↑(insert β (strictParameterRoots ht lam) : Finset _)
  have hΔ : R.IsPositiveSystem t Δ := by
    rw [show Δ = insert β (R.positiveRootsOf t (R.corootVector t lam)) from by
      simp [Δ, strictParameterRoots]]
    exact (hp.isGenericCompactRootWall ht hβ hz).isPositiveSystem_insert ht hβ
  have hd : R.IsDominant t Δ lam := by
    intro γ hγ
    rcases Finset.mem_insert.mp hγ with rfl | hg
    · exact hz.ge
    · exact ((mem_strictParameterRoots ht).mp hg).2.le
  have hi : R.IsAnalyticallyIntegral t (lam - rho Δ) := by
    obtain ⟨Γ,hΓ,_,hi⟩ := hl
    obtain ⟨P,hP,rfl⟩ := CuspidalWeyl.finite_system ht hΓ
    obtain ⟨Q,hQ,he⟩ := CuspidalWeyl.finite_system ht hΔ
    rw [← he]
    exact CuspidalWeyl.change_integral ht hP hQ hi
  obtain ⟨δ,_,hu,hδ⟩ := nondegenerateLimitExistence.{u,v,w} R inferInstance t lam Δ ht hΔ hd hi
    (fun hr => hr β hβ hz) (hp.nondegenerate ht hn Δ)
  exact ⟨δ,hu,hδ⟩

/-- The two chambers through a parameter singular only on the noncompact
pair `±β` both yield unitary limits. -/
theorem IsSingularOnlyAt.exists_adjacent_limits (hp : R.IsSingularOnlyAt lam β)
    (ht : R.IsCompactCartan t) (hl : R.IsHarishChandraParameter t lam)
    (hβ : R.IsRoot t β) (hn : ¬R.IsCompactRoot t β) (hz : R.rootPairing t lam β = 0) :
    let S := strictParameterRoots ht lam
    β ∉ S ∧ -β ∉ S ∧ ∃ δ₁ δ₂ : HilbertRepresentation.{v,w} G,
      δ₁.IsUnitary ∧ δ₂.IsUnitary ∧
      R.IsLimitOfDiscreteSeries t lam ((insert β S : Finset _) : Set _) δ₁ ∧
      R.IsLimitOfDiscreteSeries t lam ((insert (-β) S : Finset _) : Set _) δ₂ := by
  have hz' : R.rootPairing t lam (-β) = 0 := by
    rw [R.rootPairing_eq_im_apply_corootVector t ht.1] at hz ⊢
    simp [hz]
  obtain ⟨δ₁,hu₁,h₁⟩ := hp.exists_unitary_limit.{u,v,w} ht hl hβ hn hz
  obtain ⟨δ₂,hu₂,h₂⟩ := hp.neg.exists_unitary_limit.{u,v,w} ht hl
    (compactCartanRootNegation R t ht β hβ).2 (hn ∘ (R.isCompactRoot_neg_iff ht β).mp) hz'
  exact ⟨fun h => hz.not_gt ((mem_strictParameterRoots ht).mp h).2,
    fun h => hz'.not_gt ((mem_strictParameterRoots ht).mp h).2, δ₁, δ₂, hu₁, hu₂, h₁, h₂⟩

variable [MeasurableSpace G] [BorelSpace G]
namespace RealCartanRootTriple
attribute [local instance] connectedComponentNormal wallLeviExtension_normal
variable {α : h →ₗ[ℝ] ℂ} (P : R.RealCartanRootTriple h α)
  (hh : R.IsThetaStableCartan h) (hα : R.IsRealCartanRoot h α)
  (ht : R.IsCompactCartan (P.inverseCayleyCartan hh.1)) (Q : ParabolicPair R)
  (hQ : Q.splitPart = (h.toSubmodule ⊓ R.pSpace).map R.lieAlgebra.toSubmodule.subtype)
  {lam : (P.inverseCayleyCartan hh.1) →ₗ[ℝ] ℂ}
local notation "k" => P.inverseCayleyCartan (And.left hh)
local notation "b" => P.inverseCayleyRoot (And.left hh)
local notation "S" => strictParameterRoots ht lam
local notation "M" => Q.zeroLeviSubgroup
local notation "U" => P.wallLeviExtension hh ht Q hQ

include hα in
set_option maxHeartbeats 2400000 in
/-- The wall prescription on a given discrete series suffices to split its induction
when the Harish-Chandra parameter is singular exactly at the transformed root pair. -/
theorem exists_orthogonal_limits_of_wallLeviSeries [Fintype (M ⧸ U)]
    {μM : Measure Q.zeroLevi.zeroGroup} [μM.IsHaarMeasure] {δ : HilbertRepresentation.{v,i} M}
    (hR : R.IsConnectedRealPoints) (hl : R.IsHarishChandraParameter k lam)
    (hz : R.rootPairing k lam b = 0) (hp : R.IsSingularOnlyAt lam b)
    (hw : P.IsWallLeviSeries hh ht Q hQ μM S b lam δ)
    (hd : Q.IsBasicData δ 0) (hi : Q.zeroLevi.IsIrreducibleDiscreteSeries δ) :
    ∃ τ : Bool → HilbertRepresentation.{v,w} G,
      (Q.normalizedInduction δ 0).IsOrthogonalSumOf τ ∧
      ∀ a : Bool,
        let Δ := ((insert (if a then b else -b) S : Finset _) : Set (k →ₗ[ℝ] ℂ))
        (τ a).IsUnitary ∧ R.IsLimitOfDiscreteSeries k lam Δ (τ a) ∧
          R.IsNondegenerateParameter k lam Δ := by
  have hβ : R.IsRoot k b := (P.inverseCayleyRoot_isNoncompact hh).1.1.1
  have hn := P.not_isCompactRoot_inverseCayleyRoot hh
  obtain ⟨hn₁,hn₂,δ₁,δ₂,hu₁,hu₂,h₁,h₂⟩ := hp.exists_adjacent_limits.{u,v,w} ht hl hβ hn hz
  refine ⟨fun a => if a then δ₁ else δ₂, ?_, ?_⟩
  · exact P.isAdjacentLimitSum_of_wallLeviSeries hh hα ht Q hQ (P.corootGenerator_inverseCayleyRoot hh ht)
      hR hn₁ hn₂ h₁ h₂ (hp.nondegenerate ht hn _) (hp.nondegenerate ht hn _) hu₁ hu₂ hp hw hd hi
  · rintro (_|_)
    · exact ⟨hu₂, h₂, hp.nondegenerate ht hn _⟩
    · exact ⟨hu₁, h₁, hp.nondegenerate ht hn _⟩

end RealCartanRootTriple
end Langlands.RealReductive.RealReductiveGroup
