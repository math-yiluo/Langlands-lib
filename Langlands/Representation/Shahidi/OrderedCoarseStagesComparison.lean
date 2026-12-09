import Langlands.Representation.Shahidi.OrderedFlattenedInductionComparison
import Langlands.Representation.NormalizedIntertwining.BlockDiagonalStages

/-!
# Comparing the coarse and ordered induction in stages maps
-/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false

namespace Langlands.Parabolic

open GeneralLinear Geometric

universe uF uV uW uX

section FactorChange

variable {p : ℕ} [Fact p.Prime] (F : PadicField.{uF} p) (T : F.TopologicalData)
  {N : ℕ} {B D : BlockShape N} (S : BlockRefinement D)
  (e : ((i : Fin D.length) × Fin (S i).length) ≃ Fin B.length)
  (hs : ∀ q, (S q.1).size q.2 = B.size (e q))
  (σ : NormalizedIntertwining.Blocks.{uF, uV} T B)
  (hc : ∀ i j x, D.index i ((S i).index j x) =
    B.index (e ⟨i, j⟩) (Fin.cast (hs ⟨i, j⟩) x))
  {V : Fin D.length → Type uW} [∀ i, AddCommGroup (V i)] [∀ i, Module ℂ (V i)]
  {W : Fin D.length → Type uX} [∀ i, AddCommGroup (W i)] [∀ i, Module ℂ (W i)]
  {ρ : ∀ i, Representation ℂ (GeneralLinear (D.size i) F.Carrier) (V i)}
  {τ : ∀ i, Representation ℂ (GeneralLinear (D.size i) F.Carrier) (W i)}

set_option backward.isDefEq.respectTransparency.types true in
set_option maxHeartbeats 4200000 in
/-- Changing the outer factors and then flattening gives the original section
map when the inner identifications are composed with the factor change. -/
theorem orderedNestedToFlatWithFactors_precomp
    (E : letI := T.topology; ∀ i, Representation.Equiv
      ((T.normalizedProductInductionFunctor (S i)).obj
        (orderedRefinementInnerFamily F T S e hs σ i)).representation (ρ i))
    (P : ∀ i, (ρ i).Equiv (τ i)) :
    letI := T.topology
    equivTrans (T.normalizedProductInducedEquiv D P)
        (orderedNestedToFlatWithFactors F T S e hs σ hc τ (fun i => (E i).trans (P i))) =
      orderedNestedToFlatWithFactors F T S e hs σ hc ρ E := by
  let := T.topology
  let G := orderedActualFactorEquiv F T S e hs σ ρ E
  let G' := orderedActualFactorEquiv F T S e hs σ τ (fun i => (E i).trans (P i))
  have hfactor (i : Fin D.length) :
      ((G' i).toIntertwiningMap).comp ((P i).toIntertwiningMap) =
        (G i).toIntertwiningMap := by
    apply Representation.IntertwiningMap.ext
    apply LinearMap.ext
    intro x
    change (orderedInnerObjectsEquiv F T S e hs σ i)
        ((E i).symm ((P i).symm (P i x))) =
      (orderedInnerObjectsEquiv F T S e hs σ i) ((E i).symm x)
    rw [Representation.Equiv.symm_apply_apply]
  have hind := T.normalizedProductInducedMap_comp D
    (fun i => (P i).toIntertwiningMap) (fun i => (G' i).toIntertwiningMap)
  have hmap := congrArg (fun a => T.normalizedProductInducedMap D a) (funext hfactor)
  apply Representation.Equiv.ext
  funext f
  exact congrArg (orderedNestedToFlat F T B D S e hs σ hc)
    (DFunLike.congr_fun (hind.symm.trans hmap) f)

end FactorChange

open NormalizedIntertwining

section CoarseStages

variable {p : ℕ} [Fact p.Prime] (F : PadicField.{uF} p) (T : F.TopologicalData)
  {N : ℕ} (D : BlockShape N) (S : BlockRefinement D)
  (δ : ∀ i, Blocks.{uF, uV} T (S i))
  (u : ∀ i, Fin (S i).length → ℂ)

local notation "C" => (fun i => twistedBlocks T (S i) (δ i) (u i))
local notation "ρ" => (fun i => SmoothRep.representation (innerBlocks T D S δ u i))
local notation "σ₀" => flattenedSmoothFamily F T D S C

/-- Identify the flat codomain of induction in stages with an equal ordered
shape and an equal family of twisted factors. -/
def coarseStagesOrderedCast
    {Q : BlockShape N} (hQ : D.flatten S = Q)
    (τ : Blocks.{uF, uV} T Q) (hτ : HEq σ₀ τ) :
    letI := T.topology
    (induced T (D.flatten S) (flattenedSmoothFamily F T D S δ)
      (flatParameter D S u)).representation.Equiv
      (T.normalizedProductInduced Q (fun i => (τ i).representation)) := by
  let := T.topology
  subst Q
  have h := eq_of_heq hτ
  subst τ
  exact Representation.Equiv.refl _

set_option maxHeartbeats 1800000 in
/-- After transport of the flat factors, the coarse map removes the outer zero
twist and applies the canonical ordered map. -/
theorem coarseStagesOrderedCast_coarseStagesEquiv
    {Q : BlockShape N} (hQ : D.flatten S = Q)
    (label : ((i : Fin D.length) × Fin (S i).length) ≃ Fin Q.length)
    (hlabel : HEq (D.flattenBlockEquiv S) label)
    (hsize : ∀ q, (S q.1).size q.2 = Q.size (label q))
    (hindex : ∀ i j x, D.index i ((S i).index j x) =
      Q.index (label ⟨i, j⟩) (Fin.cast (hsize ⟨i, j⟩) x))
    (τ : Blocks.{uF, uV} T Q) (hτ : HEq σ₀ τ)
    (hinner : ∀ i, orderedRefinementInnerFamily F T S label hsize τ i = C i)
    (f : induced T D (innerBlocks T D S δ u) 0) :
    letI := T.topology
    coarseStagesOrderedCast F T D S δ u hQ τ hτ (coarseStagesEquiv T D S δ u f) =
      orderedNestedToFlatWithFactors F T S label hsize τ hindex ρ
        (fun i => T.normalizedProductInductionFamilyEqEquiv (S i) (hinner i))
        (T.normalizedProductInducedEquiv D (zeroTwistEquiv T (innerBlocks T D S δ u)) f) := by
  let := T.topology
  subst Q
  have ht := eq_of_heq hτ
  subst τ
  have h := orderedNestedToFlatWithFactors_heq_flattenProductInduction F T D S C
    rfl label hlabel hsize hindex σ₀ (HEq.rfl) hinner
  exact DFunLike.congr_fun (eq_of_heq h).symm _

set_option backward.isDefEq.respectTransparency.types true in
set_option maxHeartbeats 3200000 in
/-- The coarse map after flat transport also factors through any equivalent
family of outer inducing representations. -/
theorem coarseStagesOrderedCast_coarseStagesEquiv_withFactors
    {Q : BlockShape N} (hQ : D.flatten S = Q)
    (label : ((i : Fin D.length) × Fin (S i).length) ≃ Fin Q.length)
    (hlabel : HEq (D.flattenBlockEquiv S) label)
    (hsize : ∀ q, (S q.1).size q.2 = Q.size (label q))
    (hindex : ∀ i j x, D.index i ((S i).index j x) =
      Q.index (label ⟨i, j⟩) (Fin.cast (hsize ⟨i, j⟩) x))
    (τ : Blocks.{uF, uV} T Q) (hτ : HEq σ₀ τ)
    (hinner : ∀ i, orderedRefinementInnerFamily F T S label hsize τ i = C i)
    {W : Fin D.length → Type uW} [∀ i, AddCommGroup (W i)] [∀ i, Module ℂ (W i)]
    (ω : ∀ i, Representation ℂ (GeneralLinear (D.size i) F.Carrier) (W i))
    (P : letI := T.topology; ∀ i, (ρ i).Equiv (ω i))
    (f : induced T D (innerBlocks T D S δ u) 0) :
    letI := T.topology
    coarseStagesOrderedCast F T D S δ u hQ τ hτ (coarseStagesEquiv T D S δ u f) =
      orderedNestedToFlatWithFactors F T S label hsize τ hindex ω
        (fun i => (T.normalizedProductInductionFamilyEqEquiv (S i) (hinner i)).trans (P i))
        (T.normalizedProductInducedEquiv D P
          (T.normalizedProductInducedEquiv D (zeroTwistEquiv T (innerBlocks T D S δ u)) f)) := by
  let := T.topology
  trans orderedNestedToFlatWithFactors F T S label hsize τ hindex ρ
    (fun i => T.normalizedProductInductionFamilyEqEquiv (S i) (hinner i))
    (T.normalizedProductInducedEquiv D (zeroTwistEquiv T (innerBlocks T D S δ u)) f)
  · exact coarseStagesOrderedCast_coarseStagesEquiv F T D S δ u hQ label hlabel
      hsize hindex τ hτ hinner f
  · have h := orderedNestedToFlatWithFactors_precomp F T S label hsize τ hindex
      (fun i => T.normalizedProductInductionFamilyEqEquiv (S i) (hinner i)) P
    exact DFunLike.congr_fun h.symm _

end CoarseStages

end Langlands.Parabolic
