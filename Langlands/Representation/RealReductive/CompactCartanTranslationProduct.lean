import Langlands.Representation.RealReductive.TranslationBottomSummand
import Langlands.Representation.RealReductive.TensorCentralPredecessor
import Langlands.Representation.RealReductive.CentralSplittingBlock
import Langlands.Representation.RealReductive.CompactCartanWeightBasis

/-! # Composition of downward translations at a compact Cartan -/

noncomputable section
set_option autoImplicit false
open scoped TensorProduct
namespace Langlands.RealReductive
attribute [local instance 100] LieRing.ofAssociativeRing
universe u v w s i
variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] {R : RealReductiveGroup A G}
  {t : LieSubalgebra ℝ R.lieAlgebra} {Δ : Set (t →ₗ[ℝ] ℂ)}
  {lam μ ν : t →ₗ[ℝ] ℂ}

namespace RealReductiveGroup
variable {E : Type i} [AddCommGroup E] [Module ℂ E]
  {F : Type s} [AddCommGroup F] [Module ℂ F]
  {dE : R.complexLieAlgebra →ₗ⁅ℂ⁆ Module.End ℂ E}
  {dF : R.complexLieAlgebra →ₗ⁅ℂ⁆ Module.End ℂ F}
  {e : E} {f : F}

private theorem weight_tmul (he : e ∈ R.compactCartanWeightSpace dE ν)
    (hf : f ∈ R.compactCartanWeightSpace dF μ) :
    e ⊗ₜ[ℂ] f ∈ R.compactCartanWeightSpace (tensorLieAction dE dF) (ν + μ) := by
  apply R.mem_compactCartanWeightSpace.mpr
  intro X
  rw [tensorLieAction_tmul, R.mem_compactCartanWeightSpace.mp he,
    R.mem_compactCartanWeightSpace.mp hf, ← TensorProduct.smul_tmul', TensorProduct.tmul_smul,
    LinearMap.add_apply, add_smul]

private theorem bottom_weight_sum (hΔ : R.IsPositiveSystem t Δ)
    (he : R.IsCompactCartanBottomVector Δ ν dE e) (hf : R.IsCompactCartanBottomVector Δ μ dF f)
    {α β : t →ₗ[ℝ] ℂ} (hα : R.compactCartanWeightSpace dE α ≠ ⊥)
    (hβ : R.compactCartanWeightSpace dF β ≠ ⊥) :
    (∃ l : List (t →ₗ[ℝ] ℂ), (∀ γ ∈ l, γ ∈ Δ) ∧ α + β = ν + μ + l.sum) ∧
    (α + β = ν + μ → α = ν ∧ β = μ) := by
  obtain ⟨l, hl, rfl⟩ := he.2.1.2 _ hα
  obtain ⟨r, hr, rfl⟩ := hf.2.1.2 _ hβ
  have hp : ∀ γ ∈ l ++ r, γ ∈ Δ := fun γ h => (List.mem_append.mp h).elim (hl γ) (hr γ)
  have hw : ν + l.sum + (μ + r.sum) = ν + μ + (l ++ r).sum := by rw [List.sum_append]; abel
  refine ⟨⟨l ++ r, hp, hw⟩, fun h => ?_⟩
  have h0 := R.eq_nil_of_positive_root_sum_eq_zero hΔ hp
    (add_left_cancel (hw.symm.trans (h.trans (add_zero _).symm)))
  obtain ⟨rfl, rfl⟩ := List.append_eq_nil_iff.mp h0
  simp

/-- The tensor of two finite bottom lines is the full bottom line for the sum
of the weights. The ambient tensor product may be reducible. -/
theorem IsCompactCartanBottomVector.tmul [FiniteDimensional ℂ E] [FiniteDimensional ℂ F]
    (he : R.IsCompactCartanBottomVector Δ ν dE e) (hf : R.IsCompactCartanBottomVector Δ μ dF f)
    (hΔ : R.IsPositiveSystem t Δ) :
    R.IsCompactCartanBottomVector Δ (ν + μ) (tensorLieAction dE dF) (e ⊗ₜ[ℂ] f) := by
  classical
  have hew : e ∈ R.compactCartanWeightSpace dE ν := he.2.2.symm ▸ Submodule.mem_span_singleton_self e
  have hfw : f ∈ R.compactCartanWeightSpace dF μ := hf.2.2.symm ▸ Submodule.mem_span_singleton_self f
  obtain ⟨I, a, α, i₀, hi₀, ha⟩ := R.exists_compactCartanWeightBasis_containing he.1 hew he.2.1.1
  obtain ⟨J, b, β, j₀, hj₀, hb⟩ := R.exists_compactCartanWeightBasis_containing hf.1 hfw hf.2.1.1
  let _ : Finite I := a.linearIndependent.finite
  let _ : Finite J := b.linearIndependent.finite
  let _ := Fintype.ofFinite I
  let _ := Fintype.ofFinite J
  let c := a.tensorProduct b
  let wt (k : I × J) := α k.1 + β k.2
  let D := tensorLieAction dE dF
  have hc (k : I × J) : c k ∈ R.compactCartanWeightSpace D (wt k) := by
    rw [show c k = a k.1 ⊗ₜ[ℂ] b k.2 from Module.Basis.tensorProduct_apply a b k.1 k.2]
    exact weight_tmul (ha _) (hb _)
  have hshift (i : I) (j : J) := bottom_weight_sum hΔ he hf
    (α := α i) (β := β j) (fun h => a.ne_zero i ((Submodule.mem_bot ℂ).mp (h ▸ ha i)))
    (fun h => b.ne_zero j ((Submodule.mem_bot ℂ).mp (h ▸ hb j)))
  let S : Submodule ℂ (E ⊗[ℂ] F) := ⊤
  obtain ⟨hspan, himage⟩ := R.compactCartanWeightSpaces_of_subquotient c wt hc
    (S := S) (fun _ _ _ => Submodule.mem_top) (e := D) S.subtype
    (fun z => ⟨⟨z, Submodule.mem_top⟩, rfl⟩) (fun _ _ => rfl)
  have hweight (η : t →ₗ[ℝ] ℂ) : R.compactCartanWeightSpace D η =
      Submodule.span ℂ (c '' {k | wt k = η}) := by
    rw [himage, Submodule.map_comap_subtype, show S = ⊤ from rfl, top_inf_eq]
  refine ⟨?_, ⟨?_, ?_⟩, ?_⟩
  · have hne := c.ne_zero (i₀, j₀)
    simpa only [c, Module.Basis.tensorProduct_apply, hi₀, hj₀] using hne
  · exact top_unique (hspan ▸ iSup_le fun k => le_iSup _ (wt k))
  · intro η hη
    have hindex : ∃ k, wt k = η := by
      by_contra! hnone
      have hempty : c '' {k | wt k = η} = ∅ := by
        apply Set.eq_empty_iff_forall_notMem.mpr
        rintro _ ⟨k, hk, rfl⟩
        exact hnone k hk
      exact hη ((hweight η).trans (by rw [hempty, Submodule.span_empty]))
    obtain ⟨⟨i,j⟩, rfl⟩ := hindex
    exact (hshift i j).1
  · refine le_antisymm ?_ ((Submodule.span_singleton_le_iff_mem _ _).mpr (weight_tmul hew hfw))
    rw [hweight]
    apply Submodule.span_le.mpr
    rintro _ ⟨⟨i, j⟩, hk, rfl⟩
    obtain ⟨hi,hj⟩ := (hshift i j).2 hk
    obtain ⟨x, hx⟩ := Submodule.mem_span_singleton.mp (show a i ∈ ℂ ∙ e by rw [← he.2.2, ← hi]; exact ha i)
    obtain ⟨y, hy⟩ := Submodule.mem_span_singleton.mp (show b j ∈ ℂ ∙ f by rw [← hf.2.2, ← hj]; exact hb j)
    refine Submodule.mem_span_singleton.mpr ⟨y * x, ?_⟩
    simp only [c, Module.Basis.tensorProduct_apply, ← hx, ← hy, mul_smul,
      ← TensorProduct.smul_tmul', TensorProduct.tmul_smul]

end RealReductiveGroup

namespace GKModule

variable (X : GKModule.{u,v,w} R) (E : GKModule.{u,v,i} R) (F : GKModule.{u,v,s} R)

/-- The tensor associator intertwines both actions. -/
theorem isEquivalent_tensor_assoc :
    ((X.tensor E).tensor F).IsEquivalent (X.tensor (E.tensor F)) := by
  let a := TensorProduct.assoc ℂ X.Space E.Space F.Space
  refine ⟨a, fun k => ?_, fun Y => ?_⟩
  · have h : a.toLinearMap.comp (((X.tensor E).tensor F).compactAction k) =
        ((X.tensor (E.tensor F)).compactAction k).comp a.toLinearMap := by
      apply TensorProduct.ext_threefold
      intro x e f
      rfl
    exact LinearMap.congr_fun h
  · have h : a.toLinearMap.comp (((X.tensor E).tensor F).lieAction Y) =
        ((X.tensor (E.tensor F)).lieAction Y).comp a.toLinearMap := by
      apply TensorProduct.ext_threefold
      intro x e f
      change a (tensorLieAction (tensorLieAction X.lieAction E.lieAction) F.lieAction Y
        (x ⊗ₜ[ℂ] e ⊗ₜ[ℂ] f)) = tensorLieAction X.lieAction (tensorLieAction E.lieAction F.lieAction) Y
          (a (x ⊗ₜ[ℂ] e ⊗ₜ[ℂ] f))
      simp only [a, tensorLieAction_tmul, TensorProduct.add_tmul, TensorProduct.tmul_add,
        map_add, TensorProduct.assoc_tmul, add_assoc]
    exact LinearMap.congr_fun h

variable [ConnectedSpace G] [FiniteDimensional ℂ E.Space] [FiniteDimensional ℂ F.Space]

/-- The cyclic summand generated by the tensor of the selected vectors. -/
def bottomProduct (e : E.Space) (f : F.Space) : GKModule.{u,v,max i s} R :=
  (E.tensor F).ofStable ((E.tensor F).cyclicStable (e ⊗ₜ[ℂ] f))

variable {E F} {e : E.Space} {f : F.Space}

/-- The product of two bottom vectors generates a finite irreducible joint
module whose bottom weight is the sum. -/
theorem bottomProduct_spec (ht : R.IsCompactCartan t) (hΔ : R.IsPositiveSystem t Δ)
    (he : R.IsCompactCartanBottomVector Δ ν E.lieAction e)
    (hf : R.IsCompactCartanBottomVector Δ μ F.lieAction f) :
    FiniteDimensional ℂ (E.bottomProduct F e f).Space ∧ (E.bottomProduct F e f).IsIrreducible ∧
      ∃ v, R.IsCompactCartanBottomVector Δ (ν + μ) (E.bottomProduct F e f).lieAction v := by
  have h : R.IsCompactCartanBottomVector Δ (ν + μ) (E.tensor F).lieAction (e ⊗ₜ[ℂ] f) :=
    he.tmul hf hΔ
  refine ⟨?_, isIrreducible_cyclicStable_of_bottom (F := E.tensor F) ht h,
    bottomVector_cyclicStable (F := E.tensor F) h⟩
  change FiniteDimensional ℂ ↥((E.tensor F).cyclicStable (e ⊗ₜ[ℂ] f)).val
  infer_instance

/-- Two downward translations through a possibly singular intermediate parameter
agree with the single translation by the irreducible bottom product. -/
theorem translation_translation_bottomProduct (hI : R.IsInnerType) (hadm : X.IsAdmissible)
    (ht : R.IsCompactCartan t) (hΔ : R.IsPositiveSystem t Δ)
    (him : ∀ x, (lam x).re = 0) (hd : R.IsDominant t Δ lam)
    (hX : HasSpecifiedInfinitesimalCharacter R X.lieAction
      (R.compactCartanCentralCharacter ht hΔ (lam + μ + ν)))
    (he : R.IsCompactCartanBottomVector Δ (-ν) E.lieAction e)
    (hf : R.IsCompactCartanBottomVector Δ (-μ) F.lieAction f) :
    ((X.translation E (R.compactCartanCentralCharacter ht hΔ (lam + μ)) hI).translation
      F (R.compactCartanCentralCharacter ht hΔ lam) hI).IsEquivalent
      (X.translation (E.bottomProduct F e f) (R.compactCartanCentralCharacter ht hΔ lam) hI) := by
  have hb : R.IsCompactCartanBottomVector Δ (-(μ + ν)) (E.tensor F).lieAction (e ⊗ₜ[ℂ] f) := by
    rw [neg_add_rev]
    exact he.tmul hf hΔ
  have hX' : HasSpecifiedInfinitesimalCharacter R X.lieAction
      (R.compactCartanCentralCharacter ht hΔ (lam + (μ + ν))) := by rwa [← add_assoc]
  refine (X.translation_translation_equivalent E F hI hadm ht hΔ him hd hX he.2.1 hf.2.1).trans ?_
  refine ((X.isEquivalent_tensor_assoc E F).generalizedCentralBlock
    (R.compactCartanCentralCharacter ht hΔ lam) hI).trans ?_
  exact (X.translation_equivalent_cyclicStable_of_bottom (F := E.tensor F) hI ht hΔ him hd hX' hb).symm

end GKModule
end Langlands.RealReductive
