import Langlands.Representation.RealReductive.CayleyRankOneCartan
import Langlands.Representation.RealReductive.CayleyLeviClasses
import Langlands.Representation.RealReductive.FiniteIndexInducedTrace

/-! # Recognition of a single wall on the inducing Cartan -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Langlands.Archimedean Langlands.LinearLieGroup MeasureTheory
open scoped Classical InnerProductSpace
namespace Langlands.RealReductive
universe u v w i
variable {G : Type v} [Group G] [TopologicalSpace G]

section Embedding
open ContinuousLinearMap
variable {E : Type w} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  (H : Subgroup G) [H.Normal] [Fintype (G ⧸ H)] (π : H →* (E →L[ℂ] E))
  (δ : HilbertRepresentation.{v,i} G)
local notation "Q" => G ⧸ H
local notation "P" => PiLp 2 (fun _ : Q => E)
local notation "j" => finiteIndexInducedIdentityInclusion H π
local notation "a₀" => finiteIndexIdentityRepresentative H

/-- A unitary representation with a finite-index induced model contains the
original inducing action isometrically on restriction to the subgroup. -/
theorem HilbertRepresentation.exists_embedding_of_finiteIndexModel (hu : δ.IsUnitary)
    (e : δ.Space ≃ₗᵢ[ℂ] P)
    (he : ∀ (g : G) v, e (δ.action g v) = finiteIndexInducedAction H π g (e v)) :
    ∃ f : E →ₗᵢ[ℂ] δ.Space, ∀ (h : H) x, f (π h x) = δ.action h (f x) := by
  have hact (h : H) (x : E) : e.symm (j (π h x)) = δ.action h (e.symm (j x)) := by
    apply e.injective
    rw [e.apply_symm_apply, he, e.apply_symm_apply, finiteIndexInducedIdentityInclusion_intertwines]
  have hi (x : E) : ⟪j x, j x⟫_ℂ = ⟪x,x⟫_ℂ := by
    have hx : ⟪j (π (a₀)⁻¹ x), j (π (a₀)⁻¹ x)⟫_ℂ = ⟪x,x⟫_ℂ := by
      rw [PiLp.inner_apply, Finset.sum_eq_single (1 : Q)]
      · rw [finiteIndexInducedIdentityInclusion_apply, ite_eq_left rfl, ← mul_apply_eq_comp,
          ← map_mul, mul_inv_cancel, map_one, one_apply_eq_self]
      · intro q _ hq
        rw [finiteIndexInducedIdentityInclusion_apply, ite_eq_right hq, inner_zero_right]
      · exact fun h => (h (Finset.mem_univ _)).elim
    rw [← e.symm.inner_map_map, hact, hu, e.symm.inner_map_map] at hx
    exact hx
  have hn (x : E) : ‖j x‖ = ‖x‖ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    simpa only [inner_self_eq_norm_sq] using congrArg (fun z : ℂ => RCLike.re z) (hi x)
  let f : E →ₗᵢ[ℂ] P := ⟨(j).toLinearMap,hn⟩
  exact ⟨e.symm.toLinearIsometry.comp f,hact⟩
end Embedding

/-- Two distinct summands of an orthogonal sum give a proper nonzero closed
invariant subspace. -/
theorem HilbertRepresentation.IsOrthogonalSumOf.not_isIrreducible
    {ι : Type*} [Fintype ι] [Nontrivial ι] {π : HilbertRepresentation.{v,i} G}
    {ρ : ι → HilbertRepresentation.{v,w} G} (hs : π.IsOrthogonalSumOf ρ) :
    ¬ π.IsIrreducible := by
  intro hi
  obtain ⟨f,hf,ho,_⟩ := hs
  obtain ⟨a,b,hab⟩ := exists_pair_ne ι
  let V := LinearMap.range (f a).toLinearMap
  have hc : IsClosed (V : Set π.Space) := (f a).isometry.isClosedEmbedding.isClosed_range
  have hv : ∀ g, ∀ x ∈ V, π.action g x ∈ V := by
    rintro g _ ⟨y,rfl⟩
    exact ⟨_,(hf a).2 g y⟩
  have hn (k : ι) : ∃ y, f k y ≠ 0 := by
    let : Nontrivial (ρ k).Space := (hf k).1.1
    obtain ⟨y,hy⟩ := exists_ne (0 : (ρ k).Space)
    exact ⟨y,fun he => hy ((f k).injective (he.trans (map_zero (f k)).symm))⟩
  rcases hi.2 V hc hv with h | h
  · obtain ⟨y,hy⟩ := hn a
    exact hy ((Submodule.mem_bot ℂ).mp (h ▸ (show f a y ∈ V from ⟨y,rfl⟩)))
  · obtain ⟨y,hy⟩ := hn b
    obtain ⟨x,hx⟩ : f b y ∈ V := by rw [h]; trivial
    have he := ho a b hab x y
    rw [show f a x = f b y from hx] at he
    exact hy (inner_self_eq_zero.mp he)

open RealReductiveGroup
attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace
attribute [local instance] connectedComponentNormal RealCartanRootTriple.wallLeviExtension_normal
variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] [IsTopologicalGroup G] {R : RealReductiveGroup A G}
  {Q : ParabolicPair R} (D : Q.RankOneCayleyChart)
  (δ : HilbertRepresentation.{v,w} Q.zeroLeviSubgroup) (η : Q.ComplexDual)

namespace ParabolicPair.RankOneCayleyChart
local notation "B" => Q.zeroLeviCartan RealReductive.zeroLeviLieAlgebra D.h
local notation "c" => D.C.wallLeviSign D.hh D.ht Q D.hQ

/-- A test using the exponent, the action of the coroot element and the
parameter of a connected constituent on the original Levi Cartan. -/
def IsReducing : Prop :=
  η (D.C.corootInSplitPart Q D.hQ) = 0 ∧
  (∀ x, δ.action c x = D.C.corootParitySign • x) ∧
  ∃ (_ : MeasurableSpace G) (_ : BorelSpace G) (μ : Measure Q.zeroLevi.zeroGroup)
    (_ : μ.IsHaarMeasure) (p : B →ₗ[ℝ] ℂ),
    Q.zeroLevi.HasConnectedDiscreteSeriesParameter Q.zeroLevi_zeroGroup_eq_top μ δ B p ∧
    D.C.IsRegularOnNegativeCorootRoots D.hh Q D.hQ p

theorem eq_zero_iff_coroot : η = 0 ↔ η (D.C.corootInSplitPart Q D.hQ) = 0 := by
  refine ⟨fun h => by rw [h]; rfl, fun h => LinearMap.ext fun X => ?_⟩
  have hX := (D.C.splitPart_eq_corootSpan_of_compact D.hh D.ht Q D.hQ).le X.property
  obtain ⟨a,ha⟩ := Submodule.mem_span_singleton.mp hX
  have he : X = a • D.C.corootInSplitPart Q D.hQ := Subtype.ext ha.symm
  rw [he, map_smul, h, smul_zero, LinearMap.zero_apply]

variable [ConnectedSpace G] {δ η}

theorem IsReducing.wallSeries (h : D.IsReducing δ η)
    (hd : Q.zeroLevi.IsIrreducibleDiscreteSeries δ) : η = 0 ∧ Q.HasOnePairWallSeries δ := by
  obtain ⟨hz,hs,m,b,μ,hμ,p,hl,hp⟩ := h
  let : Nontrivial δ.Space := hd.1.1
  obtain ⟨x,hx⟩ := exists_ne (0 : δ.Space)
  exact ⟨(D.eq_zero_iff_coroot η).mpr hz,
    D.C.hasOnePairWallSeries_of_regularOnNegativeCorootRoots D.hh D.hα D.ht Q D.hQ hd hl hp
      ⟨x,hx,hs x⟩⟩

end ParabolicPair.RankOneCayleyChart

namespace RealReductiveGroup.RealCartanRootTriple
variable {h : LieSubalgebra ℝ R.lieAlgebra} {α : h →ₗ[ℝ] ℂ} (C : R.RealCartanRootTriple h α)
  (hh : R.IsThetaStableCartan h) (hα : R.IsRealCartanRoot h α)
  (ht : R.IsCompactCartan (C.inverseCayleyCartan hh.1))
  (hQ : Q.splitPart = (h.toSubmodule ⊓ R.pSpace).map R.lieAlgebra.toSubmodule.subtype)
  [ConnectedSpace G] [MeasurableSpace G] [BorelSpace G] {μ : Measure Q.zeroLevi.zeroGroup}
  [μ.IsHaarMeasure] {δ} {lam : C.inverseCayleyCartan hh.1 →ₗ[ℝ] ℂ}
local notation "k" => C.inverseCayleyCartan (And.left hh)
local notation "b" => C.inverseCayleyRoot (And.left hh)
local notation "N" => C.inverseCayleyNormal (And.left hh)
local notation "B" => Q.zeroLeviCartan zeroLeviLieAlgebra h
local notation "L" => C.wallLeviForm hh Q hQ
local notation "U" => C.wallLeviExtension hh ht Q hQ
local notation "M" => Q.zeroLeviSubgroup

set_option maxHeartbeats 1800000 in
/-- The finite-index model on the wall recovers a parameter and scalar on
the original inducing data satisfying the rank-one test. -/
theorem isReducing_of_wallLeviSeries [Fintype (M ⧸ U)]
    (hd : Q.zeroLevi.IsIrreducibleDiscreteSeries δ)
    (hl : R.IsHarishChandraParameter k lam) (hz : R.rootPairing k lam b = 0)
    (hp : R.IsSingularOnlyAt lam b)
    (hw : C.IsWallLeviSeries hh ht Q hQ μ (strictParameterRoots ht lam) b lam δ) :
    (⟨h,hh,α,hα,C,ht,hQ⟩ : Q.RankOneCayleyChart).IsReducing δ 0 := by
  have hn : lam N = 0 := by
    apply Complex.ext
    · exact IsHarishChandraParameter.re_eq_zero R ht hl _
    · rw [← C.corootGenerator_inverseCayleyRoot hh ht,
        ← R.compactCartanCorootEvaluation_eq_im_generator, R.compactCartanCorootEvaluation_apply,
        hz, mul_zero, Complex.zero_im]
  obtain ⟨σ,hσ,π,hπ,hs,e,he⟩ := hw
  have hk := Q.zeroLeviCartan_isCompactCartan zeroLeviLieAlgebra hh hQ
  have hu : Q.IsBasicData δ 0 := ⟨Q.isCuspidal_of_hasCompactCartan ⟨_,hk⟩, .inl hd⟩
  have hcon : Q.zeroLevi.HasConnectedDiscreteSeriesParameter Q.zeroLevi_zeroGroup_eq_top μ δ B
      (L lam) := by
    obtain ⟨j,hj⟩ := δ.exists_embedding_of_finiteIndexModel U π hu.isUnitary e he
    refine ⟨σ,hσ,j,fun g x => ?_⟩
    rw [← hπ]
    exact hj _ _
  have hr := Q.zeroLevi.isRegularParameter_of_connectedDiscreteSeriesParameter
    Q.zeroLevi_zeroGroup_eq_top μ hk hcon
  refine ⟨rfl, ?_, inferInstance, inferInstance, μ, inferInstance, L lam, hcon, ?_⟩
  · have hs' := C.wallLeviSign_action_of_induced hh ht Q hQ (δ := δ) π hs e he
    rw [(C.coroot_parity_of_single_pair hh ht R.isInnerType_of_connectedSpace hn hp).2] at hs'
    exact hs'
  · apply (C.isSingularOnlyAt_wallParameterLift_iff hh hα ht Q hQ R.isInnerType_of_connectedSpace hr).mp
    rwa [C.wallParameterLift_wallLeviForm hh hα ht Q hQ hn]
end RealReductiveGroup.RealCartanRootTriple

namespace ParabolicPair
variable (Q) [ConnectedSpace G]

/-- The initial tests for some attached chart characterize the zero-exponent
single-pair wall prescription. -/
theorem exists_isReducing_iff (hd : Q.zeroLevi.IsIrreducibleDiscreteSeries δ) :
    (∃ D : Q.RankOneCayleyChart, D.IsReducing δ η) ↔ η = 0 ∧ Q.HasOnePairWallSeries δ := by
  constructor
  · rintro ⟨D,hD⟩
    exact RankOneCayleyChart.IsReducing.wallSeries D hD hd
  · rintro ⟨rfl,m,b,h,α,C,hh,hα,ht,hQ,lam,f,μ,hμ,hl,hz,hp,hw⟩
    exact ⟨_,C.isReducing_of_wallLeviSeries hh hα ht hQ hd hl hz hp hw⟩

/-- The test implies reducibility and gives the transformed decomposition. -/
theorem reducible_and_hasCayleyDecomposition_of_isReducing (hR : R.IsConnectedRealPoints)
    (hd : Q.zeroLevi.IsIrreducibleDiscreteSeries δ)
    (ht : ∃ D : Q.RankOneCayleyChart, D.IsReducing δ η) :
    ¬ (Q.normalizedInduction δ η).IsIrreducible ∧ Q.HasCayleyDecomposition δ η := by
  obtain ⟨rfl,hw⟩ := (Q.exists_isReducing_iff δ η hd).mp ht
  obtain ⟨hb,τ,hs,hf⟩ := HasOnePairWallSeries.exists_fine_limits.{u,v,w,w} Q δ hw hR hd
  have hc := (Q.nonempty_rankOneCayleyChart_iff.mp ⟨ht.choose⟩).1
  have hu : Q.IsBasicData δ 0 := ⟨hc,.inl hd⟩
  exact ⟨hs.not_isIrreducible, Q.hasCayleyDecomposition_of_fineLimits δ 0 hR hb
    (Q.isUnitary_normalizedInduction δ 0 R.isInnerType_of_connectedSpace hu.isUnitary
      (fun _ => rfl)) τ hs hf⟩

end ParabolicPair
end Langlands.RealReductive
