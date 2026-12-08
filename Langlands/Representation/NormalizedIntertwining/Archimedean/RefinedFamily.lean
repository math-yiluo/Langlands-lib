import Langlands.Representation.NormalizedIntertwining.Archimedean.RefinedEquivalence
import Langlands.Representation.NormalizedIntertwining.Archimedean.CompactFamilyTransport
import Langlands.Representation.NormalizedIntertwining.Archimedean.RestrictionRegular
import Langlands.Representation.NormalizedIntertwining.RefinementWeyl

/-! # Meromorphic families in the induction-in-stages models -/

noncomputable section

namespace Langlands.NormalizedIntertwining.Archimedean

open GeneralLinear Geometric Langlands.Archimedean LeviTensor
open scoped TensorProduct

set_option backward.isDefEq.respectTransparency false

attribute [local instance 100] LieRing.ofAssociativeRing

variable {F : Type} [RCLike F] {N : ℕ} {B : BlockShape N}

section Transport

variable {A D D' : BlockShape N} {α : Blocks F A} {δ : Blocks F D} {δ' : Blocks F D'}
  {a : Fin A.length → ℂ} {t : Fin D.length → ℂ} {t' : Fin D'.length → ℂ}

private theorem blocks_heq (h : D = D')
    (hδ : ∀ i, HEq (δ i) (δ' (Fin.cast (congrArg BlockShape.length h) i))) : HEq δ δ' := by
  cases h
  exact heq_of_eq (funext fun i => eq_of_heq (hδ i))

private def transportInducedTarget (h : D = D') (hδ : HEq δ δ') (ht : HEq t t')
    (L : inducedKFinite α a ≃ₗ[ℂ] inducedKFinite δ t) :
    inducedKFinite α a ≃ₗ[ℂ] inducedKFinite δ' t' := by
  cases h
  cases hδ
  cases ht
  exact L

private theorem transportInducedTarget_mem (h : D = D') (hδ : HEq δ δ') (ht : HEq t t')
    (L : inducedKFinite α a ≃ₗ[ℂ] inducedKFinite δ t)
    (hL : L.toLinearMap ∈ HarishChandraPair.coefficientIntertwiners
      (inducedRep α a) (inducedLie α a) (inducedRep δ t) (inducedLie δ t)) :
    (transportInducedTarget h hδ ht L).toLinearMap ∈ HarishChandraPair.coefficientIntertwiners
      (inducedRep α a) (inducedLie α a) (inducedRep δ' t') (inducedLie δ' t') := by
  cases h
  cases hδ
  cases ht
  exact hL

private theorem transportInducedTarget_apply_coe (h : D = D') (hδ : HEq δ δ') (ht : HEq t t')
    (L : inducedKFinite α a ≃ₗ[ℂ] inducedKFinite δ t) (f : inducedKFinite α a) :
    (transportInducedTarget h hδ ht L f).val = (L f).val := by
  cases h
  cases hδ
  cases ht
  rfl

private theorem transportInducedTarget_compactRestriction (h : D = D') (hδ : HEq δ δ')
    (ht : HEq t t') (L : inducedKFinite α a ≃ₗ[ℂ] inducedKFinite δ t)
    (f : inducedKFinite α a) (k : unitaryCompact F N) (m : D'.Levi F) :
    compactRestriction (transportInducedTarget h hδ ht L f) k m =
      compactRestriction (L f) k (h.symm ▸ m) := by
  cases h
  cases hδ
  cases ht
  rfl

end Transport

variable (π : Blocks F B) (C : BlockRefinement B) (δ : ∀ i, Blocks F (C i))
  (v : ∀ i, Fin (C i).length → ℝ)
  (E : ∀ i, (π i).KFinite ≃ₗ[ℂ] inducedKFinite (δ i) (fun j => (v i j : ℂ)))
  (hE : ∀ i, (E i).toLinearMap ∈ HarishChandraPair.coefficientIntertwiners
    (π i).gkRep (π i).gkLie (inducedRep (δ i) fun j => (v i j : ℂ))
    (inducedLie (δ i) fun j => (v i j : ℂ)))
  (κ : CompactFactor F N) (κᵢ : ∀ i, CompactFactor F (B.size i))
  (σ : Equiv.Perm (Fin B.length))

local notation "Bσ" => permutedShape B σ
local notation "Cσ" => permutedRefinement B C σ
local notation "D" => B.flatten C
local notation "τ" => refinedPermutation B C σ
local notation "πσ" => permutedBlocks σ π
local notation "δD" => flattenedBlocks (S := C) δ
local notation "δτ" => permutedBlocks τ δD
local notation "δσ" => (fun i => δ (σ⁻¹ i))
local notation "vσ" => (fun i => v (σ⁻¹ i))
local notation "t" => refinedParameter B C v

private theorem permutedFlatten_length : ((Bσ).flatten Cσ).length = (D).length :=
  (congrArg BlockShape.length (permutedShape_flatten B C σ)).trans rfl

private theorem permutedFlatten_index_match (k : Fin ((Bσ).flatten Cσ).length) :
    (B.flattenBlockEquiv C).symm
      ((τ).symm (Fin.cast (permutedFlatten_length C σ) k)) =
      (Equiv.sigmaCongrLeft (β := fun j : Fin B.length => Fin (C j).length) σ.symm)
        (((Bσ).flattenBlockEquiv Cσ).symm k) := by
  obtain ⟨q, rfl⟩ := ((Bσ).flattenBlockEquiv Cσ).surjective k
  have hq : Fin.cast (permutedFlatten_length C σ)
        ((Bσ).flattenBlockEquiv Cσ q) = permutedFlattenBlockEquiv B C σ q :=
    Fin.ext (permutedFlattenBlockEquiv_val B C σ q).symm
  rw [hq, Equiv.symm_apply_apply]
  simp only [permutedFlattenBlockEquiv, Equiv.trans_apply, Equiv.symm_apply_apply]
  rfl

/-- Flattening the permuted refinement gives the permuted family of inner blocks. -/
theorem permutedFlatten_blocks_heq :
    HEq (flattenedBlocks (S := Cσ) δσ) δτ := by
  apply blocks_heq (permutedShape_flatten B C σ)
  intro i
  let block (q : (j : Fin B.length) × Fin (C j).length) := δ q.1 q.2
  have hblock (q q') (hq : q = q') : HEq (block q) (block q') := by
    subst q'
    rfl
  exact hblock _ _ (permutedFlatten_index_match C σ i).symm

private theorem parameter_heq {A A' : BlockShape N} {a : Fin A.length → ℂ}
    {a' : Fin A'.length → ℂ} (h : A = A')
    (ha : ∀ i, a i = a' (Fin.cast (congrArg BlockShape.length h) i)) : HEq a a' := by
  cases h
  exact heq_of_eq (funext ha)

/-- Refining the permuted exponent gives the permuted refined exponent. -/
theorem permutedFlatten_parameter_heq (s : Fin B.length → ℂ) :
    HEq (refinedParameter Bσ Cσ vσ (permutedParameter σ s)) (permutedParameter τ (t s)) := by
  apply parameter_heq (permutedShape_flatten B C σ)
  intro i
  let z (q : (j : Fin B.length) × Fin (C j).length) : ℂ := s q.1 + (v q.1 q.2 : ℂ)
  exact congrArg z (permutedFlatten_index_match C σ i).symm

/-- Refinement of the permuted coarse model, indexed by the permuted flattened shape. -/
def refinementTargetEquiv (s : Fin B.length → ℂ) :
    inducedKFinite πσ (permutedParameter σ s) ≃ₗ[ℂ] inducedKFinite δτ (permutedParameter τ (t s)) :=
  transportInducedTarget (permutedShape_flatten B C σ) (permutedFlatten_blocks_heq C δ σ)
    (permutedFlatten_parameter_heq C v σ s)
    (refinementEquiv πσ Cσ δσ vσ (fun i => E (σ⁻¹ i)) (fun i => hE (σ⁻¹ i))
      (permutedParameter σ s) κ (fun i => κᵢ (σ⁻¹ i)))

theorem refinementTargetEquiv_apply_coe (s : Fin B.length → ℂ)
    (f : inducedKFinite πσ (permutedParameter σ s)) :
    (refinementTargetEquiv π C δ v E hE κ κᵢ σ s f).val =
      (refinementEquiv πσ Cσ δσ vσ (fun i => E (σ⁻¹ i)) (fun i => hE (σ⁻¹ i))
        (permutedParameter σ s) κ (fun i => κᵢ (σ⁻¹ i)) f).val :=
  transportInducedTarget_apply_coe _ _ _ _ _

theorem refinementTargetEquiv_mem_coefficientIntertwiners (s : Fin B.length → ℂ) :
    (refinementTargetEquiv π C δ v E hE κ κᵢ σ s).toLinearMap ∈
      HarishChandraPair.coefficientIntertwiners
        (inducedRep πσ (permutedParameter σ s)) (inducedLie πσ (permutedParameter σ s))
        (inducedRep δτ (permutedParameter τ (t s))) (inducedLie δτ (permutedParameter τ (t s))) :=
  transportInducedTarget_mem _ _ _ _ (refinementEquiv_mem_coefficientIntertwiners _ _ _ _ _ _ _ _ _)

private theorem refinementTargetEquiv_compactRestriction_eq (s s' : Fin B.length → ℂ)
    (f : inducedKFinite πσ (permutedParameter σ s))
    (f' : inducedKFinite πσ (permutedParameter σ s'))
    (hf : compactRestriction f = compactRestriction f') :
    compactRestriction (refinementTargetEquiv π C δ v E hE κ κᵢ σ s f) =
      compactRestriction (refinementTargetEquiv π C δ v E hE κ κᵢ σ s' f') := by
  funext k m
  unfold refinementTargetEquiv
  rw [transportInducedTarget_compactRestriction, transportInducedTarget_compactRestriction]
  exact congrFun (congrFun (refinementEquiv_compactRestriction_eq _ _ _ _ _ _ _ _ _ _ _ _ hf) k) _

private theorem differentiable_refinedParameter :
    Differentiable ℂ (refinedParameter B C v) :=
  differentiable_pi.mpr fun k => (differentiable_apply ((B.flattenBlockEquiv C).symm k).1).add
    (differentiable_const _)

set_option maxHeartbeats 800000 in
/-- Induction in stages and affine restriction transport the denominator and numerator
of a meromorphic family. -/
theorem exists_refinementFamily
    (hδ : ∀ i j, IsAdmissibleGKModule (δ i j).gkRep)
    (P' : MeromorphicFamily δD δτ id (permutedParameter τ))
    (hden : ∃ s, P'.den (t s) ≠ 0) :
    ∃ P : MeromorphicFamily π πσ id (permutedParameter σ),
      (∀ s, P.den s = P'.den (t s)) ∧ ∀ s f,
        refinementTargetEquiv π C δ v E hE κ κᵢ σ s ((P.num s).1 f) =
          (P'.num (t s)).1 (refinementEquiv π C δ v E hE s κ κᵢ f) := by
  let R := P'.pullback t (differentiable_refinedParameter C v) hden
  let L s := refinementEquiv π C δ v E hE s κ κᵢ
  let L' s := refinementTargetEquiv π C δ v E hE κ κᵢ σ s
  let A (s : Fin B.length → ℂ) : InducedMap π s δD (t s) :=
    ⟨(L s).toLinearMap, refinementEquiv_mem_coefficientIntertwiners _ _ _ _ _ _ _ _ _⟩
  let A' (s : Fin B.length → ℂ) :
      InducedMap δτ (permutedParameter τ (t s)) πσ (permutedParameter σ s) :=
    ⟨(L' s).symm.toLinearMap, symm_mem_coefficientIntertwiners _
      (refinementTargetEquiv_mem_coefficientIntertwiners π C δ v E hE κ κᵢ σ s)⟩
  have hAdm (i : Fin (D).length) : IsAdmissibleGKModule (δτ i).gkRep :=
    hδ ((B.flattenBlockEquiv C).symm (τ⁻¹ i)).1 ((B.flattenBlockEquiv C).symm (τ⁻¹ i)).2
  have hA (s : Fin B.length → ℂ) (f : inducedKFinite π s) :
      compactRestriction (L s f) =
        compactRestriction (L 0 (changeExponents B π s 0 f)) :=
    refinementEquiv_compactRestriction_eq _ _ _ _ _ _ _ _ _ _ _ _
      (compactRestriction_changeExponents B π s 0 f).symm
  have hA' (s : Fin B.length → ℂ) (g : inducedKFinite δτ (permutedParameter τ (t s))) :
      compactRestriction ((L' s).symm g) =
        compactRestriction ((L' 0).symm
          (changeExponents (permutedShape D τ) δτ (permutedParameter τ (t s))
            (permutedParameter τ (t 0)) g)) := by
    let g₀ := changeExponents (permutedShape D τ) δτ (permutedParameter τ (t s))
      (permutedParameter τ (t 0)) g
    let f₀ := changeExponents Bσ πσ (permutedParameter σ s) (permutedParameter σ 0)
      ((L' s).symm g)
    have hf : L' 0 f₀ = g₀ := by
      apply compactRestriction_injective _
      rw [← refinementTargetEquiv_compactRestriction_eq π C δ v E hE κ κᵢ σ s 0
        ((L' s).symm g) f₀ (compactRestriction_changeExponents Bσ πσ _ _ _).symm]
      change compactRestriction (L' s ((L' s).symm g)) = compactRestriction g₀
      rw [LinearEquiv.apply_symm_apply, compactRestriction_changeExponents]
    change compactRestriction ((L' s).symm g) = compactRestriction ((L' 0).symm g₀)
    rw [← hf, LinearEquiv.symm_apply_apply]
    exact (compactRestriction_changeExponents Bσ πσ _ _ _).symm
  obtain ⟨P, hP, hnum⟩ := R.exists_comp_of_compactConstant hAdm A A' hA hA'
  refine ⟨P, fun s => congrFun hP s, fun s f => ?_⟩
  change L' s ((P.num s).1 f) = (P'.num (t s)).1 (L s f)
  rw [hnum s f]
  exact (L' s).apply_symm_apply _

end Langlands.NormalizedIntertwining.Archimedean
