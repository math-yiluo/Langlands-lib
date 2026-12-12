import Langlands.Algebra.FiniteDimensionalLieHighestWeight
import Langlands.Representation.RealReductive.ComplexCoefficientDualCompactWeightProof
import Langlands.Representation.RealReductive.ComplexCoefficientDualTopWeightStatement

noncomputable section

open Langlands.Algebra Langlands.Archimedean Langlands.Archimedean.Kostant Langlands.Shimura
open scoped BigOperators

set_option autoImplicit false

namespace Langlands.RealReductive

attribute [local instance 100] LieRing.ofAssociativeRing

universe w

/-- Identify the highest eigenspace with the extremal circle weight line. -/
theorem complexCoefficientDualTopWeight : ComplexCoefficientDualTopWeightStatement.{w} := by
  classical
  intro n W _ _ _ ξ wt hirr hwt ρ hρ c hc
  let ν (i : Fin n) : ℤ := -wt false i.rev + wt true i
  let score (a : Fin n → ℤ) := ∑ i, ν i * a i
  let δ := contragredientLie ξ
  let g (b : Bool) (i : Fin n) : ℝ := if b then -(c i : ℝ) else (c i : ℝ)
  let μ (b : Bool) (i : Fin n) : ℂ :=
    if b then -(wt true i : ℂ) else -(wt false i.rev : ℂ)
  have hc' : StrictAnti fun i => (c i : ℝ) := fun _ _ h => Int.cast_lt.mpr (hc h)
  obtain ⟨f, hf⟩ := complexCoefficientDualCompactWeight n W ξ wt hirr hwt _ hc'
  have hf' : IsProductHighestWeightVectorFor δ g μ f := hf
  have hginj (b : Bool) : Function.Injective (g b) := by
    cases b
    · exact hc'.injective
    · exact neg_injective.comp hc'.injective
  have hscore (a : Fin n → ℤ) :
      (∑ b : Bool, ∑ i, μ b i * (if b then -(a i : ℝ) else (a i : ℝ) : ℝ)) =
        (score a : ℂ) := by
    simp only [μ, Fintype.sum_bool, ite_true, Bool.false_eq_true, ite_false, score, ν]
    push_cast
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  have heigen (a : Fin n → ℤ) : δ (compactDiagonalGrading a) f = (score a : ℂ) • f := by
    have h := hf'.2.2 (compactDiagonalGrading a) fun _ _ _ hij => Matrix.diagonal_apply_ne _ hij
    simp only [compactDiagonalGrading, productDiagonalGrading, Matrix.diagonal_apply_eq] at h
    rwa [hscore] at h
  have htop := productDiagonalGrading_eigenspaces δ
    (isIrreducibleLieRepresentation_dual ξ hirr) hginj hf'
  change (δ (compactDiagonalGrading c)).eigenspace
      (∑ b : Bool, ∑ i, μ b i * (if b then -(c i : ℝ) else (c i : ℝ) : ℝ)) =
        Submodule.span ℂ {f} ∧
      ∀ η : ℂ, (∑ b : Bool, ∑ i, μ b i * (if b then -(c i : ℝ) else (c i : ℝ) : ℝ)).re <
        η.re → (δ (compactDiagonalGrading c)).eigenspace η = ⊥ at htop
  rw [hscore] at htop
  refine ⟨f, hf.1, ?_, ?_, ?_⟩
  · exact ((hρ c).circleWeightSpace_eq_eigenspace _).trans htop.1
  · intro k hk
    change circleWeightSpace (fun z => (ρ.comp (compactDiagonalCircle c)) z) k = ⊥
    rw [(hρ c).circleWeightSpace_eq_eigenspace k]
    apply htop.2
    simpa only [Complex.intCast_re] using (Int.cast_lt.mpr hk : (score c : ℝ) < (k : ℝ))
  · intro z
    have hs (i : Fin n) :
        ρ (Pi.mulSingle i (z i)) f = ((z i : ℂ) ^ ν i) • f := by
      let a : Fin n → ℤ := Pi.single i 1
      have hsc : score a = ν i := by
        simp [score, a, Pi.single_apply, Finset.sum_ite_eq']
      have hdiag : compactDiagonalCircle a (z i) = Pi.mulSingle i (z i) := by
        funext j
        by_cases hij : j = i
        · subst j
          change z i ^ a i = _
          simp [a]
        · change z i ^ a j = _
          simp [a, hij]
      have h := (hρ a).circleWeightSpace_eq_eigenspace (score a)
      have hm : f ∈ circleWeightSpace (fun x => (ρ.comp (compactDiagonalCircle a)) x) (score a) :=
        h.symm ▸ Module.End.mem_eigenspace_iff.mpr (heigen a)
      have hz := mem_circleWeightSpace.mp hm (z i)
      change ρ (compactDiagonalCircle a (z i)) f = _ at hz
      rwa [hdiag, hsc] at hz
    have hp (s : Finset (Fin n)) :
        ρ (∏ i ∈ s, Pi.mulSingle i (z i)) f = (∏ i ∈ s, (z i : ℂ) ^ ν i) • f := by
      induction s using Finset.induction_on with
      | empty => simp
      | insert i s hi ih =>
        rw [Finset.prod_insert hi, Finset.prod_insert hi, map_mul, Module.End.mul_apply,
          ih, map_smul, hs i, smul_smul, mul_comm]
    simpa only [Finset.univ_prod_mulSingle] using hp Finset.univ

end Langlands.RealReductive
