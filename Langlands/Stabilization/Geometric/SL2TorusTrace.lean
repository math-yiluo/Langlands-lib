import Langlands.Stabilization.Geometric.SL2ParabolicTrace
import Langlands.Stabilization.Geometric.SL2GeometricFactorProof

/-! # The torus sum for the split rank-one parabolic difference -/

noncomputable section
set_option autoImplicit false
open Langlands.Global Langlands.Stabilization.Ordinary.TestRestrictions
open scoped Classical

universe u v w r

namespace Langlands.Stabilization.Geometric

variable {F : Type u} [Field F] [NumberField F] {G : GlobalKGroup F}
    {Z : GlobalCentralTorus G} {ζ : Z.Character} {V : Finset (Place F)}
    {TV : GeometricTests ζ V} {P : ParabolicTerms.{u,v,w,r} TV}

/-- Only finiteness of the evaluated summand is needed for the invariant
expansion at a given test function. -/
theorem CoefficientFamilies.invariantForm_of_finite {B : DistributionBasis ζ V TV}
    (A : CoefficientFamilies.{u,v,w,r} B) (k : GeometricRange) (f : TV.space)
    (hf : (Function.support (A.invariantTerm k f)).Finite) :
    A.invariantForm k f = ∑ᶠ x, A.invariantTerm k f x := by
  let s := hf.toFinset.image Sigma.fst
  let t := fun p => (A.invariant k p).support
  have hp (p : ζ.Part V) :
      (A.invariantBlocks k p).val f = ∑ j ∈ t p, A.invariantTerm k f ⟨p, j⟩ := by
    simp only [invariantBlocks, Module.Basis.repr_symm_apply, Finsupp.linearCombination_apply,
      Finsupp.sum, Submodule.coe_sum, Submodule.coe_smul_of_tower, LinearMap.sum_apply,
      LinearMap.smul_apply, smul_eq_mul, t, invariantTerm, DistributionBasis.invariant]
  have hs (x : B.Γ) (h : A.invariantTerm k f x ≠ 0) : x.1 ∈ s :=
    Finset.mem_image_of_mem _ (hf.mem_toFinset.mpr h)
  have hb : (Function.support fun p => (A.invariantBlocks k p).val f) ⊆ (s : Set _) := by
    intro p h
    by_contra hn
    apply h
    refine (hp p).trans ?_
    exact Finset.sum_eq_zero fun j _ => Classical.byContradiction fun he => hn (hs ⟨p, j⟩ he)
  have ht : Function.support (A.invariantTerm k f) ⊆ (s.sigma t : Set B.Γ) := by
    intro x h
    exact Finset.mem_sigma.mpr ⟨hs x h, Finsupp.mem_support_iff.mpr (left_ne_zero_of_mul h)⟩
  rw [invariantForm, DistributionBasis.blockSum, finsum_eq_sum_of_support_subset _ hb,
    finsum_eq_sum_of_support_subset _ ht, Finset.sum_sigma]
  exact Finset.sum_congr rfl fun p _ => hp p

namespace SL2ParabolicData

variable (K : SL2ParabolicData P)
    {H : V → Type*} [∀ i, AddCommGroup (H i)] [∀ i, Module ℂ (H i)]
    {X : V → Type*} [∀ i, Nonempty (X i)]
    {p : MultilinearMap ℂ H TV.space} (D : ProductEvaluation p X)
    (C J : ∀ i, Submodule ℂ (H i))
    (E : EpsilonData (P.places K.M K.m) J (P.term K.M).basis.Γ)

/-- The summands of the invariant expansion on the diagonal torus evaluated
on the localized epsilon transform. -/
def torusTerms : TV.space →ₗ[ℂ] ((P.term K.M).basis.Γ → ℂ) :=
  LinearMap.pi fun x => (P.term K.M).coefficients.a x •
    ((LinearMap.proj x).comp (E.localized D))

variable (hb : ∀ f, AtTwo C f → (∀ i, f i ∈ J i) →
    ∀ x, ∃ o, K.Binary (p := p) J E f o x)
    (t : TV.space) (ht : t ∈ twoPlaceZero p C Set.univ J)

include hb ht

theorem torusTerms_eq :
    K.torusTerms D J E t = P.endoscopicTerm K.M t - P.invariantTerm K.M t := by
  funext x
  let S := twoPlaceZero p C Set.univ J
  have eq : ((LinearMap.proj x).comp (E.localized D)).domRestrict S =
      ((P.term K.M).endoscopicWeighted x - (P.term K.M).weighted x).domRestrict S := by
    unfold S
    rw [D.twoPlaceZero_eq C J]
    apply ProductEvaluation.ext_products
    rintro f ⟨hf, hj⟩
    obtain ⟨o, ho⟩ := hb f hf hj x
    exact (K.difference sl2GeometricFactor D J E f hj o x ho).symm
  have he : E.localized D t x =
      (P.term K.M).endoscopicWeighted x t - (P.term K.M).weighted x t :=
    DFunLike.congr_fun eq ⟨t, ht⟩
  change (P.term K.M).coefficients.a x * E.localized D t x = _
  rw [he, mul_sub, Pi.sub_apply, ParabolicTerms.endoscopicTerm, K.coefficients]
  rfl

variable (hi : (Function.support (P.invariantTerm K.M t)).Finite)
    (he : (Function.support (P.endoscopicTerm K.M t)).Finite)

include hi he

theorem finite_torusTerms : (Function.support (K.torusTerms D J E t)).Finite := by
  rw [K.torusTerms_eq D C J E hb t ht]
  exact (he.union hi).subset (Function.support_sub _ _)

theorem sub_par_torus :
    P.endoscopicPar t - P.invariantPar t = (1 / 2 : ℂ) * ∑ᶠ x, K.torusTerms D J E t x := by
  rw [ParabolicTerms.endoscopicPar, ParabolicTerms.invariantPar, ← Finset.sum_sub_distrib,
    Finset.sum_eq_single_of_mem K.M (Finset.mem_univ _) (fun N _ hn => (hn (K.unique N)).elim),
    K.weylRatio sl2GeometricFactor, ← mul_sub, ← finsum_sub_distrib he hi,
    K.torusTerms_eq D C J E hb t ht]
  rfl

theorem sub_par_representative (g : (P.term K.M).tests.space)
    (hg : ∀ x, (P.term K.M).basis.invariant x g = E.localized D t x) :
    P.endoscopicPar t - P.invariantPar t =
      (1 / 2 : ℂ) * (P.term K.M).coefficients.invariantForm .orbital g := by
  have h : (P.term K.M).coefficients.invariantTerm .orbital g = K.torusTerms D J E t := by
    funext x
    rw [CoefficientFamilies.invariantTerm, hg]
    rfl
  have hf := K.finite_torusTerms D C J E hb t ht hi he
  rw [K.sub_par_torus D C J E hb t ht hi he,
    CoefficientFamilies.invariantForm_of_finite _ _ _ (by rw [h]; exact hf), h]

end SL2ParabolicData
end Langlands.Stabilization.Geometric
