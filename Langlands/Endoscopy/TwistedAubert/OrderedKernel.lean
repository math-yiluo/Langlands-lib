import Langlands.Representation.Parabolic.OrderedRefinementTensorInduction
import Langlands.Representation.Induction.FiniteProductTensorBijectiveProof
import Langlands.Representation.Induction.CompactQuotientProof

/-! # Evaluation kernels in ordered induction by stages -/

noncomputable section
namespace Langlands.Parabolic
open GeneralLinear Geometric Induction
universe u v

private theorem eval_zero_on_subgroup {G : Type u} [Group G] [TopologicalSpace G]
    {V : Type v} [AddCommGroup V] [Module ℂ V] {P : Subgroup G}
    {σ : Representation ℂ P V} (f : SmoothFunctions P σ)
    (h : eval _ _ f 1 = 0) (a : G) (ha : a ∈ P) : eval _ _ f a = 0 := by
  have he := eval_covariant P σ f ⟨a,ha⟩ 1
  rw [mul_one,h,map_zero] at he
  exact he

variable {p : ℕ} [Fact p.Prime] (E : PadicField.{u} p) (D : E.TopologicalData)
  {n : ℕ} (B M : BlockShape n) (S : BlockRefinement M)
  (e : ((i : Fin M.length) × Fin (S i).length) ≃ Fin B.length)
  (hs : ∀ a, (S a.1).size a.2 = B.size (e a))
  (hc : ∀ i k x, M.index i ((S i).index k x) =
    B.index (e ⟨i,k⟩) (Fin.cast (hs ⟨i,k⟩) x))

set_option maxHeartbeats 1000000 in
/-- The outer value at one is zero exactly when the original section vanishes
on the whole coarse parabolic. -/
theorem orderedRefinementInductionEquiv_kernel {V : Type v} [AddCommGroup V] [Module ℂ V]
    (σ : Representation ℂ (B.Levi E.Carrier) V)
    (hσ : letI := D.topology; IsSmooth σ) :
    letI := D.topology
    letI := D.generalLinearTopologicalGroup n
    ∀ f, eval _ _ ((orderedRefinementInductionEquiv E D B M S e hs hc σ hσ).symm f) 1 = 0 ↔
      ∀ a ∈ M.parabolic E.Carrier, eval _ _ f a = 0 := by
  let := D.topology
  let := D.generalLinearTopologicalGroup n
  let := D.leviTopologicalGroup M
  let U := orderedRefinementInductionEquiv E D B M S e hs hc σ hσ
  intro f
  constructor
  · intro hz a ha
    have hv := eval_zero_on_subgroup (U.symm f) hz a ha
    have he := orderedRefinementInductionEquiv_eval E D B M S e hs hc σ hσ (U.symm f) a
    change eval _ _ (U (U.symm f)) a = _ at he
    rw [U.apply_symm_apply] at he
    refine he.trans ?_
    rw [hv]
    rfl
  · intro hz
    apply FiniteProductTensorBijective.smoothFunctions_ext _ _
    intro m
    rw [orderedRefinementInductionEquiv_symm_eval,mul_one,
      hz (M.leviEmbedding E.Carrier m) (M.leviInParabolic E.Carrier m).property,smul_zero]
    rfl

set_option maxHeartbeats 1400000 in
set_option backward.isDefEq.respectTransparency.types false in
/-- In the tensor model the remaining comparison is pointwise on outer sections. -/
theorem orderedRefinementTensorInductionEquiv_kernel :
    letI := D.topology
    letI := D.generalLinearTopologicalGroup n
    ∀ (π : ∀ i, SmoothRep.{0,u,v} ℂ (GeneralLinear (B.size i) E.Carrier)) f,
      eval _ _ (orderedRefinementTensorInductionEquiv E D B M S e hs hc π f) 1 = 0 ↔
        ∀ a ∈ M.parabolic E.Carrier, eval _ _ f a = 0 := by
  let := D.topology
  let := D.generalLinearTopologicalGroup n
  let := D.leviTopologicalGroup M
  intro π f
  let A := orderedRefinementTensorFactors E D B M S e hs π
  let σ := B.blockTensor (fun i => (π i).representation)
  let E₀ := FiniteTensor.glRefinementEquiv E D B M S e hs π
  let E₁ : Representation.Equiv
      (D.normalizedRefinedInduced M S
        (σ.comp (B.leviRefinementEquiv M S e hs E.Carrier).symm.toMonoidHom))
      (RefinedInductionTensor.refinedRepresentation E D M S A) :=
    smoothInducedEquiv (refinedParabolic E.Carrier M S)
      (twistEquiv (D.refinedParabolicHalfModulus M S)
        (Representation.Equiv.mk E₀.toLinearEquiv
          (fun q => E₀.isIntertwining' (refinedLeviProjection E.Carrier M S q))))
  let E₂ := (refinedInductionTensor.{u,v} p E D n M S A).some.val
  have hσ : IsSmooth σ := FiniteTensor.isSmooth_external _ (fun i => (π i).property)
  let U := orderedRefinementInductionEquiv E D B M S e hs hc σ hσ
  change (E₁.trans E₂).toLinearEquiv (eval _ _ (U.symm f) 1) = 0 ↔ _
  exact (E₁.trans E₂).toLinearEquiv.map_eq_zero_iff.trans
    (orderedRefinementInductionEquiv_kernel E D B M S e hs hc σ hσ f)

end Langlands.Parabolic
