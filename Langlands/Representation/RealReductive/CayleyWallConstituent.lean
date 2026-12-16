import Langlands.Representation.RealReductive.CayleyWallDecomposition
import Langlands.Representation.RealReductive.CayleyFullLeviDecomposition
import Langlands.Representation.Archimedean.FiniteIndexInductionDecomposition

/-! # Recognition of a wall series from one connected constituent -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Langlands.Archimedean Langlands.LinearLieGroup MeasureTheory
open scoped Classical InnerProductSpace
namespace Langlands.RealReductive
universe u v w i
variable {G : Type v} [Group G] [TopologicalSpace G]

namespace HilbertRepresentation
section Extension
variable (H : Subgroup G) (σ : HilbertRepresentation.{v,w} H) {c : G} {a : ℂ}
  (hc : c ∈ Subgroup.center G) (hc₂ : c ^ 2 = 1) (ha₂ : a ^ 2 = 1)
  (hcompat : ∀ h : c ∈ H, ∀ x, σ.action ⟨c,h⟩ x = a • x)
  (δ : HilbertRepresentation.{v,i} G) (j : σ.Space →ₗᵢ[ℂ] δ.Space)
  (hj : ∀ (h : H) x, j (σ.action h x) = δ.action h (j x))
  (hs : ∀ x, δ.action c (j x) = a • j x)
local notation "U" => (H ⊔ Subgroup.zpowers c : Subgroup G)
local notation "π" => centralInvolutionAction H σ hc hc₂ ha₂ hcompat

include hj hs in
theorem centralInvolutionAction_intertwines (g : U) (x : σ.Space) :
    j (π g x) = δ.action g (j x) := by
  let ι := Subgroup.inclusion (show H ≤ U from le_sup_left)
  let z : U := ⟨c, (show Subgroup.zpowers c ≤ U from le_sup_right) (Subgroup.mem_zpowers c)⟩
  have hι (h : H) : π (ι h) = σ.action h :=
    centralInvolutionAction_inclusion H σ hc hc₂ ha₂ hcompat h
  have hz : π z x = a • x := centralInvolutionAction_sign H σ hc hc₂ ha₂ hcompat z.property x
  obtain ⟨h,he|he⟩ := exists_factor_of_mem_sup_involution H hc hc₂ g
  · rw [show g = ι h from Subtype.ext he, hι, hj]; rfl
  · rw [show g = ι h * z from Subtype.ext he, map_mul, mul_apply_eq_comp, hz, hι, hj]
    change δ.action h (j (a • x)) = δ.action (h.val * c) (j x)
    rw [map_mul, mul_apply_eq_comp, hs, map_smul]
end Extension

section Reciprocity
variable {E : Type w} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  (H : Subgroup G) [H.Normal] [Fintype (G ⧸ H)] (π : H →* (E →L[ℂ] E))
  (δ : HilbertRepresentation.{v,i} G)
local notation "Q" => G ⧸ H
local notation "P" => PiLp 2 (fun _ : Q => E)

/-- Sum a map from the inducing space over coset coordinates, correcting
each term by the inverse of the chosen representative. -/
def finiteIndexFrobeniusSum (j : E →L[ℂ] δ.Space) : P →L[ℂ] δ.Space :=
  ∑ q : Q, (δ.action q.out⁻¹).comp (j.comp (PiLp.proj 2 (fun _ : Q => E) q))

omit [CompleteSpace E] [H.Normal] in
theorem finiteIndexFrobeniusSum_apply (j : E →L[ℂ] δ.Space) (x : P) :
    finiteIndexFrobeniusSum H δ j x = ∑ q : Q, δ.action q.out⁻¹ (j (x q)) := by
  simp only [finiteIndexFrobeniusSum, sum_apply, ContinuousLinearMap.comp_apply]; rfl

omit [CompleteSpace E] in
theorem finiteIndexFrobeniusSum_intertwines (j : E →L[ℂ] δ.Space)
    (hj : ∀ (h : H) x, j (π h x) = δ.action h (j x)) (g : G) (x : P) :
    finiteIndexFrobeniusSum H δ j (finiteIndexInducedAction H π g x) =
      δ.action g (finiteIndexFrobeniusSum H δ j x) := by
  rw [finiteIndexFrobeniusSum_apply, finiteIndexFrobeniusSum_apply, map_sum,
    ← Equiv.sum_comp (Equiv.mulRight (QuotientGroup.mk' H g))
      (fun q : Q => δ.action g (δ.action q.out⁻¹ (j (x q))))]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [finiteIndexInducedAction_apply, hj, ← mul_apply_eq_comp, ← map_mul]
  have hh : q.out⁻¹ * (finiteIndexInductionCocycle H q g : G) =
      g * (q * QuotientGroup.mk' H g).out⁻¹ := by
    simp only [finiteIndexInductionCocycle, mul_assoc, inv_mul_cancel_left]
  rw [hh, map_mul, mul_apply_eq_comp]; rfl

/-- An embedding on the inducing subgroup determines the full model if both
full representations are irreducible unitary. -/
theorem exists_equiv_finiteIndexInducedAction_of_embedding
    (hu : ∀ h x y, ⟪π h x, π h y⟫_ℂ = ⟪x,y⟫_ℂ)
    (hi : IsTopologicallyIrreducible (finiteIndexInducedAction H π))
    (hδ : δ.IsIrreducible) (hδu : δ.IsUnitary) (j : E →ₗᵢ[ℂ] δ.Space)
    (hj : ∀ (h : H) x, j (π h x) = δ.action h (j x)) :
    ∃ e : δ.Space ≃ₗᵢ[ℂ] P, ∀ g x, e (δ.action g x) = finiteIndexInducedAction H π g (e x) := by
  let T := finiteIndexFrobeniusSum H δ j.toContinuousLinearMap
  have hT (x : P) : T x = ∑ q : Q, δ.action q.out⁻¹ (j (x q)) :=
    finiteIndexFrobeniusSum_apply H δ j.toContinuousLinearMap x
  have he := finiteIndexFrobeniusSum_intertwines H π δ j.toContinuousLinearMap hj
  have hn : T ≠ 0 := by
    intro h
    have hzero (x : E) : j x = 0 := by
      have h' := hT (finiteIndexInducedIdentityInclusion H π x)
      rw [h, zero_apply, Finset.sum_eq_single (1 : Q)] at h'
      · rw [finiteIndexInducedIdentityInclusion_apply, ite_eq_left rfl, hj,
          ← mul_apply_eq_comp, ← map_mul, show (1 : Q).out⁻¹ *
            (finiteIndexIdentityRepresentative H : G) = 1 from inv_mul_cancel _, map_one,
          one_apply_eq_self] at h'
        exact h'.symm
      · intro q _ hq
        rw [finiteIndexInducedIdentityInclusion_apply, ite_eq_right hq, map_zero, map_zero]
      · simp
    let : Nontrivial P := hi.1
    obtain ⟨x,hx⟩ := exists_ne (0 : P)
    exact hx (PiLp.ext fun q => j.injective ((hzero (x q)).trans (map_zero j).symm))
  obtain ⟨e,he'⟩ := exists_linearIsometryEquiv_of_nonzero_boundedIntertwiner
    _ _ (inner_finiteIndexInducedAction H π hu) hδu hi hδ ⟨T,he⟩ hn
  refine ⟨e.symm,fun g x => e.injective ?_⟩
  rw [e.apply_symm_apply, he', e.apply_symm_apply]
end Reciprocity

section Model
variable (H : Subgroup G) [H.Normal] (σ : HilbertRepresentation.{v,w} H)
  {c : G} {a : ℂ} (hc : c ∈ Subgroup.center G) (hc₂ : c ^ 2 = 1)
  [(H ⊔ Subgroup.zpowers c : Subgroup G).Normal]
  [Fintype (G ⧸ (H ⊔ Subgroup.zpowers c : Subgroup G))]
local notation "U" => (H ⊔ Subgroup.zpowers c : Subgroup G)

include hc hc₂ in
/-- Recognize the representation induced from the extension across `c` using
one embedded constituent and the action of `c` there. -/
theorem exists_centralInvolutionModel_of_embedding (δ : HilbertRepresentation.{v,i} G)
    (hδ : δ.IsIrreducible) (hu : δ.IsUnitary) (hi : σ.IsIrreducible)
    (j : σ.Space →ₗᵢ[ℂ] δ.Space) (hj : ∀ (h : H) x, j (σ.action h x) = δ.action h (j x))
    (hs : ∀ x, δ.action c (j x) = a • j x)
    (hd : ∀ g ∉ U, ∀ T : σ.Space →L[ℂ] σ.Space,
      (∀ (h : H) x, T (σ.action h x) = σ.action (MulAut.conjNormal g h) (T x)) → T = 0)
    (hz : c ∈ U) :
    ∃ π : U →* (σ.Space →L[ℂ] σ.Space),
      (∀ x : H, π (Subgroup.inclusion (show H ≤ U from le_sup_left) x) = σ.action x) ∧
      (∀ v, π ⟨c,hz⟩ v = a • v) ∧
      ∃ e : δ.Space ≃ₗᵢ[ℂ] PiLp 2 (fun _ : G ⧸ U => σ.Space),
        ∀ g x, e (δ.action g x) = finiteIndexInducedAction U π g (e x) := by
  have hcompat : ∀ h : c ∈ H, ∀ x, σ.action ⟨c,h⟩ x = a • x := by
    intro h x
    apply j.injective
    rw [hj, map_smul]; exact hs x
  have ha₂ : a ^ 2 = 1 := by
    let : Nontrivial σ.Space := hi.1
    obtain ⟨x,hx⟩ := exists_ne (0 : σ.Space)
    apply smul_left_injective ℂ (show j x ≠ 0 from fun he => hx (j.injective (he.trans (map_zero j).symm)))
    change a ^ 2 • j x = (1 : ℂ) • j x
    rw [one_smul, sq, ← smul_smul, ← hs, ← map_smul, ← hs,
      ← mul_apply_eq_comp, ← map_mul, ← sq, hc₂, map_one, one_apply_eq_self]
  have hσ : σ.IsUnitary := by
    intro g x y
    rw [← j.inner_map_map, hj, hj, hu, j.inner_map_map]
  let π := centralInvolutionAction H σ hc hc₂ ha₂ hcompat
  have hπ := centralInvolutionAction_inner H σ hc hc₂ ha₂ hcompat hσ
  have hι := centralInvolutionAction_inclusion H σ hc hc₂ ha₂ hcompat
  refine ⟨π,hι,centralInvolutionAction_sign H σ hc hc₂ ha₂ hcompat hz,
    exists_equiv_finiteIndexInducedAction_of_embedding U π δ hπ ?_ hδ hu j
      (centralInvolutionAction_intertwines H σ hc hc₂ ha₂ hcompat δ j hj hs)⟩
  apply isTopologicallyIrreducible_finiteIndexInducedAction U π hπ
    (centralInvolutionAction_irreducible H σ hc hc₂ ha₂ hcompat hi)
  intro g hg T hT
  apply hd g hg T
  intro h x
  rw [← hι h, ← hι (MulAut.conjNormal g h)]
  exact hT _ x
end Model
end HilbertRepresentation

private theorem central_action_of_eigenvector (δ : HilbertRepresentation.{v,w} G)
    (hi : δ.IsIrreducible) (hu : δ.IsUnitary) {c : G} (hc : c ∈ Subgroup.center G)
    {a : ℂ} (hs : ∃ x : δ.Space, x ≠ 0 ∧ δ.action c x = a • x) (y : δ.Space) :
    δ.action c y = a • y := by
  obtain ⟨b,hb⟩ := exists_eq_scalar_of_unitary_commute δ.action hu hi (δ.action c)
    fun g => (show Commute c g from (Subgroup.mem_center_iff.mp hc g).symm).map δ.action
  obtain ⟨x,hx,he⟩ := hs
  rw [hb, smul_apply, ContinuousLinearMap.id_apply] at he ⊢
  rw [smul_left_injective ℂ hx he]

namespace RealReductiveGroup
attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace
variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] [IsTopologicalGroup G]
  {R : RealReductiveGroup A G} {h t : LieSubalgebra ℝ R.lieAlgebra}

private theorem strict_chamber_of_singular_pair {lam β : t →ₗ[ℝ] ℂ}
    (ht : R.IsCompactCartan t) (hβ : R.IsRoot t β) (hp : R.IsSingularOnlyAt lam β)
    (hz : R.rootPairing t lam β = 0) :
    β ∉ strictParameterRoots ht lam ∧
    R.IsPositiveSystem t ((insert β (strictParameterRoots ht lam) : Finset _) : Set _) ∧
    R.IsDominant t ((insert β (strictParameterRoots ht lam) : Finset _) : Set _) lam := by
  refine ⟨fun h => hz.not_gt ((mem_strictParameterRoots ht).mp h).2, ?_, ?_⟩
  · simpa [strictParameterRoots] using (hp.isGenericCompactRootWall ht hβ hz).isPositiveSystem_insert ht hβ
  · intro γ hγ
    rcases Finset.mem_insert.mp hγ with rfl | hg
    · exact hz.ge
    · exact ((mem_strictParameterRoots ht).mp hg).2.le

namespace RealCartanRootTriple
attribute [local instance] connectedComponentNormal wallLeviExtension_normal
variable [ConnectedSpace G] [MeasurableSpace G] [BorelSpace G]
  {α : h →ₗ[ℝ] ℂ} (C : R.RealCartanRootTriple h α)
  (hh : R.IsThetaStableCartan h) (hα : R.IsRealCartanRoot h α)
  (ht : R.IsCompactCartan (C.inverseCayleyCartan hh.1)) (Q : ParabolicPair R)
  (hQ : Q.splitPart = (h.toSubmodule ⊓ R.pSpace).map R.lieAlgebra.toSubmodule.subtype)
  {lam : (C.inverseCayleyCartan hh.1) →ₗ[ℝ] ℂ}
local notation "k" => C.inverseCayleyCartan (And.left hh)
local notation "b" => C.inverseCayleyRoot (And.left hh)
local notation "S" => strictParameterRoots ht lam
local notation "M" => Q.zeroLeviSubgroup
local notation "H" => Subgroup.connectedComponentOfOne M
local notation "U" => C.wallLeviExtension hh ht Q hQ
local notation "c" => C.wallLeviSign hh ht Q hQ
local notation "B" => Q.zeroLeviCartan zeroLeviLieAlgebra h

variable {μ : Measure Q.zeroLevi.zeroGroup} [μ.IsHaarMeasure]
  {δ : HilbertRepresentation.{v,w} Q.zeroLeviSubgroup}
  {σ : HilbertRepresentation.{v,w} (Subgroup.connectedComponentOfOne Q.zeroLeviSubgroup)}

include hα in
set_option maxHeartbeats 2200000 in
/-- On a single wall, recognize the inducing discrete series by its connected
constituent. Only a sign outside the identity component needs to be tested. -/
theorem hasOnePairWallSeries_of_connectedConstituent
    (hl : R.IsHarishChandraParameter k lam) (hz : R.rootPairing k lam b = 0)
    (hp : R.IsSingularOnlyAt lam b) (hd : Q.zeroLevi.IsIrreducibleDiscreteSeries δ)
    (hσ : Q.zeroLevi.identityComponent.IsDiscreteSeriesOfParameter
      (Q.zeroLevi.identityComponentCartanSubalgebra B) (C.wallLeviConnectedParameter hh Q hQ lam)
      (Q.zeroLevi.componentSliceMeasure Q.zeroLevi_zeroGroup_eq_top μ) σ)
    (j : σ.Space →ₗᵢ[ℂ] δ.Space) (hj : ∀ (g : H) x, j (σ.action g x) = δ.action g (j x))
    (hs : c ∉ H → ∃ x : δ.Space, x ≠ 0 ∧ δ.action c x = wallResidualSign S b lam • x) :
    Q.HasOnePairWallSeries δ := by
  have hb : R.IsRoot k b := (C.inverseCayleyRoot_isNoncompact hh).1.1.1
  have hz' : R.rootPairing k lam (-b) = 0 := by
    rw [R.rootPairing_eq_im_apply_corootVector k ht.1] at hz ⊢
    simp [hz]
  obtain ⟨hs₁,ha,hdom⟩ := strict_chamber_of_singular_pair ht hb hp hz
  obtain ⟨hs₂,ha',_⟩ := strict_chamber_of_singular_pair ht (compactCartanRootNegation R k ht b hb).2 hp.neg hz'
  have hg := C.corootGenerator_inverseCayleyRoot hh ht
  have hbasic : Q.IsBasicData δ 0 := ⟨Q.isCuspidal_of_hasCompactCartan
    ⟨_,Q.zeroLeviCartan_isCompactCartan zeroLeviLieAlgebra hh hQ⟩,Or.inl hd⟩
  have hsign (x : σ.Space) : δ.action c (j x) = wallResidualSign S b lam • j x := by
    by_cases hc : c ∈ H
    · have h := C.wallLeviConnectedSeries_sign hh hα ht Q hQ ha hg R.isInnerType_of_connectedSpace
        hs₁ hs₂ ha' hl hdom hσ hc x
      exact (hj ⟨c,hc⟩ x).symm.trans ((congrArg j h).trans (map_smul j _ _))
    · exact central_action_of_eigenvector δ hd.1 hbasic.isUnitary
        (C.wallLeviSign_mem_center hh ht Q hQ) (hs hc) (j x)
  let : Finite (M ⧸ U) := C.wallLeviExtension_finite hh ht Q hQ
  let f := Fintype.ofFinite (M ⧸ U)
  refine ⟨inferInstance,inferInstance,h,α,C,hh,hα,ht,hQ,lam,f,μ,inferInstance,hl,hz,hp,σ,hσ,?_⟩
  let : (H ⊔ Subgroup.zpowers c : Subgroup M).Normal := C.wallLeviExtension_normal hh ht Q hQ
  let : Fintype (M ⧸ (H ⊔ Subgroup.zpowers c : Subgroup M)) := f
  exact HilbertRepresentation.exists_centralInvolutionModel_of_embedding H σ
    (C.wallLeviSign_mem_center hh ht Q hQ) (C.wallLeviSign_sq hh ht Q hQ) δ hd.1 hbasic.isUnitary
    hσ.2.2.2.2.1 j hj hsign
    (C.wallLeviConnectedSeries_intertwiner_eq_zero hh hα ht Q hQ ha hg ha' hl hσ)
    (C.wallLeviExtensionSign hh ht Q hQ).property

include hα in
set_option maxHeartbeats 1600000 in
/-- The transformed decomposition at exponent zero for a discrete series
with the specified connected constituent and sign. -/
theorem hasCayleyDecomposition_of_connectedConstituent (hR : R.IsConnectedRealPoints)
    (hl : R.IsHarishChandraParameter k lam) (hz : R.rootPairing k lam b = 0)
    (hp : R.IsSingularOnlyAt lam b) (hd : Q.zeroLevi.IsIrreducibleDiscreteSeries δ)
    (hσ : Q.zeroLevi.identityComponent.IsDiscreteSeriesOfParameter
      (Q.zeroLevi.identityComponentCartanSubalgebra B) (C.wallLeviConnectedParameter hh Q hQ lam)
      (Q.zeroLevi.componentSliceMeasure Q.zeroLevi_zeroGroup_eq_top μ) σ)
    (j : σ.Space →ₗᵢ[ℂ] δ.Space) (hj : ∀ (g : H) x, j (σ.action g x) = δ.action g (j x))
    (hs : c ∉ H → ∃ x : δ.Space, x ≠ 0 ∧ δ.action c x = wallResidualSign S b lam • x) :
    Q.HasCayleyDecomposition δ 0 := by
  have hbasic : Q.IsBasicData δ 0 := ⟨Q.isCuspidal_of_hasCompactCartan
    ⟨_,Q.zeroLeviCartan_isCompactCartan zeroLeviLieAlgebra hh hQ⟩,Or.inl hd⟩
  exact Q.hasCayleyDecomposition_of_wallSeries δ hR hd hbasic.isUnitary
    (C.hasOnePairWallSeries_of_connectedConstituent hh hα ht Q hQ hl hz hp hd hσ j hj hs)

end RealCartanRootTriple
end RealReductiveGroup
end Langlands.RealReductive
