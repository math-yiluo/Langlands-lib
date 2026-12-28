import Langlands.Endoscopy.GenericIntertwining.ArchimedeanWallGraphCompact
import Langlands.Endoscopy.GenericIntertwining.ArchimedeanLevelReduction
import Langlands.Representation.RealReductive.InductionInStagesProof
import Langlands.Representation.RealReductive.InductionFrobenius
import Langlands.Representation.RealReductive.SmoothInductionHilbertEquiv
import Langlands.Representation.RealReductive.Bridge.HarishChandraOrthogonalSum

/-! # Compact-finite lifting to a refined parabolic -/

noncomputable section
set_option autoImplicit false
namespace Langlands.Endoscopy.GenericIntertwining.SmoothModel.PrincipalGraph

open Langlands.RealReductive Langlands.Archimedean ParabolicPair

universe u v b d

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] {R : RealReductiveGroup 𝔸 G}
  {P : ParabolicPair R} {σ : HilbertRepresentation.{v,b} P.zeroLeviSubgroup}
  {x : P.ComplexDual}

local notation "K" => R.maximalCompact

set_option maxHeartbeats 600000 in
private theorem reconstruct (hu : σ.IsUnitary) (hi : σ.IsIrreducible)
    (y : P.normalizedInductionSpace σ x)
    (hy : y ∈ kFiniteVectors (P.normalizedInduction σ x).toFrechet.linearRepresentation K) :
    ∃ F ∈ kFiniteVectors (Ind P σ x) K, P.normalizedInductionEmbed σ x F = y := by
  let π := P.normalizedInduction σ x
  have ha : IsAdmissibleLC π.toFrechet.action K :=
    P.isAdmissible_normalizedInduction_of_isIrreducible σ x hu hi
  have hs : y ∈ smoothVectorsFrechet R π.toFrechet :=
    kFiniteVectors_le_smoothVectorsFrechet R π.toFrechet ha hy
  let h := (HilbertSmooth.toSmooth R π).symm ⟨y,hs⟩
  let F := P.smoothInductionReconstruct σ x h
  have he : P.normalizedInductionEmbed σ x F = y := P.embed_smoothInductionReconstruct σ x h
  refine ⟨F, ?_, he⟩
  obtain ⟨T, hT⟩ := (P.normalizedInductionEmbed σ x).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr (P.injective_normalizedInductionEmbed σ x))
  have hf : FiniteDimensional ℂ (Submodule.span ℂ
      (Set.range fun k : K => P.normalizedInductionRep σ x k y)) := hy
  refine (mem_kFiniteVectors_iff _ _ _).mpr ?_
  apply Submodule.finiteDimensional_of_le (S₂ := (Submodule.span ℂ
    (Set.range fun k : K => P.normalizedInductionRep σ x k y)).map T)
  apply Submodule.span_le.mpr
  rintro _ ⟨k,rfl⟩
  refine ⟨_, Submodule.subset_span ⟨k,rfl⟩, ?_⟩
  change T (P.normalizedInductionRep σ x k y) = _
  rw [← he, P.normalizedInductionRep_embed]
  exact DFunLike.congr_fun hT _

variable {A : ParabolicPair P.zeroLevi} {τ : HilbertRepresentation.{v,d} A.zeroLeviSubgroup}
  {α : A.ComplexDual} {a : PrincipalGraph P.zeroLevi σ (A.normalizedInduction τ α)}

local notation "S" => P.refinement A
local notation "δ" => P.refinementCoefficient A τ
local notation "ν" => P.parabolicRefinementParameter A α x
local notation "U" => ParabolicPair.normalizedInductionSmooth (S) (δ) (ν)

/-- Viewed in stages, the refined section pairs with the original one in the graph
of the inducing map at every element of the group. -/
def Relates (a : PrincipalGraph P.zeroLevi σ (A.normalizedInduction τ α))
    (F : P.normalizedInductionSmooth σ x) (H : U) : Prop :=
  ∀ g : G, (F.val g, (stagesSection τ α x H).val g) ∈ a.space

set_option maxHeartbeats 1200000
variable {F F' : P.normalizedInductionSmooth σ x}
  {H H' : (P.refinement A).normalizedInductionSmooth (P.refinementCoefficient A τ)
    (P.parabolicRefinementParameter A α x)}

theorem Relates.of_compact (h : ∀ k : K, (F.val k, (stagesSection τ α x H).val k) ∈ a.space) :
    a.Relates F H := by
  intro g
  obtain ⟨k,s,rfl⟩ := P.exists_compact_mul_inducing g
  rw [P.apply_mul_inducing_of_mem_normalizedInductionSmooth σ x F.property,
    P.apply_mul_inducing_of_mem_normalizedInductionSmooth _ x (stagesSection τ α x H).property,
    P.inducingRep_apply, P.inducingRep_apply]
  exact a.space.smul_mem _ (a.stable _ _ _ (h k))

theorem Relates.injective (h : a.Relates F H) (h' : a.Relates F' H) : F = F' := by
  apply Subtype.ext
  funext g
  apply sub_eq_zero.mp
  apply a.left
  simpa only [Prod.mk_sub_mk, sub_self] using a.space.sub_mem (h g) (h' g)

theorem Relates.unique (h : a.Relates F H) (h' : a.Relates F H') : H = H' := by
  apply (S).injective_normalizedInductionEmbed (δ) (ν)
  apply (P.refinementEquivalence A τ α x).injective
  rw [P.refinementEquivalence_embed, P.refinementEquivalence_embed]
  exact congrArg (P.normalizedInductionEmbed _ x)
    (Subtype.ext (funext fun g => a.unique (h g) (h' g)))

attribute [local instance] RealReductiveGroup.maximalCompactMeasurableSpace
  RealReductiveGroup.maximalCompactBorelSpace

/-- Each compact-finite section lifts to a compact-finite smooth section for the
refined parabolic, with the inner exponent fixed. -/
theorem exists_lift (a : PrincipalGraph P.zeroLevi σ (A.normalizedInduction τ α))
    (hu : τ.IsUnitary) (hi : τ.IsIrreducible) (hF : F ∈ kFiniteVectors (Ind P σ x) K) :
    ∃ H ∈ kFiniteVectors (Ind (S) (δ) (ν)) K, a.Relates F H := by
  obtain ⟨ψ,hψ,hg,hk⟩ := a.exists_compact hF
  let e := P.refinementEquivalence A τ α x
  let y := P.compactPictureVector x hψ
  have hy : e.symm y ∈ kFiniteVectors
      ((S).normalizedInduction (δ) (ν)).toFrechet.linearRepresentation K := by
    exact map_mem_kFiniteVectors_of_intertwines_subgroup
      (ρ₁ := (P.normalizedInduction (A.normalizedInduction τ α) x).toFrechet.linearRepresentation)
      (ρ₂ := ((S).normalizedInduction (δ) (ν)).toFrechet.linearRepresentation)
      e.symm.toLinearEquiv.toLinearMap K (fun k t => P.refinementEquivalence_symm_action A τ α x k t) hk
  obtain ⟨H,hH,he⟩ := reconstruct (P := S) (x := ν) (σ := δ)
    (WeylLift.refinement_unitary hu) (WeylLift.refinement_irreducible hi) (e.symm y) hy
  refine ⟨H,hH,Relates.of_compact ?_⟩
  have he' : P.normalizedInductionEmbed (A.normalizedInduction τ α) x (stagesSection τ α x H) = y := by
    rw [← P.refinementEquivalence_embed, he]
    exact e.apply_symm_apply y
  have hc : P.normalizedInductionCompactRestriction (A.normalizedInduction τ α) x
      (stagesSection τ α x H) = ψ := by
    apply ContinuousMap.toLp_injective (p := 2) (𝕜 := ℂ) R.maximalCompactHaar
    exact congrArg Subtype.val he'
  intro k
  rw [← hc] at hg
  exact hg k

end Langlands.Endoscopy.GenericIntertwining.SmoothModel.PrincipalGraph
