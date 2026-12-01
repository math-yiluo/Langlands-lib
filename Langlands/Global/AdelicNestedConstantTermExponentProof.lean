import Langlands.Global.AdelicNestedConstantTermExponentStatement
import Langlands.Global.AdelicCuspidalProductVanishing
import Langlands.Global.AdelicParabolicCuspidalVanishingReduction
import Langlands.Global.AdelicConstantTermAutomorphyProof
import Langlands.Global.AdelicStandardConstantTerm
import Langlands.Global.AdelicLeadingExponentDirectness
import Langlands.Global.AdelicExponentLocalization
import Langlands.Global.AdelicWeakConstantTermComponentExtraction

/-! # Exponents of nested constant terms

For `R ≤ R' ≤ Q`, an exponent of a nonzero summand of `φ_R` restricts to an exponent in the
given decomposition of `φ_{R'}`. A polynomial in a single left shift annihilates both constant
terms. Independence of the joint generalized eigenspaces and injectivity on a generalized
eigenspace with eigenvalue outside the roots of the polynomial give the result. -/

noncomputable section

open CategoryTheory AlgebraicGeometry Polynomial
open scoped CategoryTheory.MonObj

set_option autoImplicit false

namespace Langlands.Global

open Langlands.GroupScheme AdelicGroupPoints Langlands.HarishChandraSchwartz
  Langlands.Automorphic.GroupSchemeFunctions

attribute [local instance] StandardParabolicFamily.positiveSplitComponentCommGroup

open StandardParabolicFamily in
/-- Each nonzero summand of a nested constant term has an exponent whose restriction occurs
in the given decomposition of the larger constant term. -/
theorem nestedConstantTermExponent : NestedConstantTermExponentStatement := by
  intro F _ _ G _ _ _ fam N d hsmooth Kinf rho Q R R' hRR' hR'Q φ hφ n s c hc hφR n' k ex f hf
    hφR' κ hκ hcκ
  classical
  by_contra hnot
  push Not at hnot
  let restricted := fam.nestedExponentRestrict hRR' κ
  have hnot_mem : restricted ∉ Finset.univ.image ex := by
    intro hmem
    obtain ⟨j, -, hj⟩ := Finset.mem_image.mp hmem
    exact hnot j hj.symm
  obtain ⟨a, ha⟩ := fam.exists_positiveSplitComponent_parameterPower_ne R'
    restricted (Finset.univ.image ex) hnot_mem
  let L : Module.End ℂ (AdelicGroupPoints F G → ℂ) :=
    adelicLeftShift (map F (fam.P R') G (fam.p R') a.val)
  let z : Fin k → ℂ := fun j => parameterPower F (fam.P R') (ex j) a.val
  let eigenvalue := parameterPower F (fam.P R') restricted a.val
  let pol : ℂ[X] := ∏ j, (X - C (z j)) ^ (n' + 1)
  -- The factor indexed by `j` kills `f j`.
  have hkill : aeval L pol (fam.constantTerm R' φ) = 0 := by
    rw [hφR']
    refine aeval_prod_apply_sum_eq_zero L Finset.univ _ f (fun j _ => ?_)
    have h := fam.list_prod_exponentDifference_eq_zero_of_polynomialOrbit R' (hf j)
      (List.replicate (n' + 1) a) (List.length_replicate ..)
    simp only [List.map_replicate, List.prod_replicate,
      unnormalizedExponentDifference_eq_adelicLeftShift] at h
    rw [map_pow, map_sub, aeval_X, aeval_C]
    exact h
  -- The larger constant term is invariant under `U_{R'}(𝔸)` and integrable along `R`.
  have hφinv := hφ.1
  have hφc : Continuous φ := hφ.2.1.1
  obtain ⟨hφR'c, hφR'inv⟩ := fam.constantTerm_continuous_and_invariant hR'Q hφc hφinv
  have hrad : fam.IsRadicalInvariant R' (fam.constantTerm R' φ) := by
    intro u g
    apply hφR'inv
    apply Subgroup.mem_sup_left
    obtain ⟨v, hv⟩ := SubgroupFunctor.mem_range.mp u.2
    exact ⟨v, by simpa [AdelicGroupPoints.map_apply] using hv⟩
  have hint : fam.HasIntegrableConstantTerm R (fam.constantTerm R' φ) :=
    fun g => fam.integrable_constantTermIntegrand_of_le R' R hRR' hφR'c hφR'inv g
  have htrans : fam.constantTerm R (fam.constantTerm R' φ) = fam.constantTerm R φ :=
    fam.constantTerm_constantTerm_of_le_of_rationalParabolicInvariant hRR' hφc
      (fun x hx g => hφinv x
        (fam.rationalImage_le_parabolicQuotientSubgroup_of_le (hRR'.trans hR'Q) hx) g)
  -- Transitivity and commutation with the constant term give `p(L) φ_R = 0`.
  have hzeroR : aeval L pol (fam.constantTerm R φ) = 0 := by
    rw [← htrans, ← fam.constantTerm_aeval_adelicLeftShift hRR' a pol ⟨hrad, hint⟩, hkill]
    funext g
    unfold StandardParabolicFamily.constantTerm AdelicGroupPoints.subgroupConstantTerm
    simp
  -- The lift of `a` to `A_R` shows that `p(L)` preserves its joint generalized eigenspaces.
  obtain ⟨b, hb, -⟩ := fam.exists_positiveSplitComponent_lift_with_values hRR' a
  have hLb : L = fam.splitComponentRepresentation R b := by
    apply LinearMap.ext
    intro v
    funext g
    change v (map F (fam.P R') G (fam.p R') a.val * g) = v (map F (fam.P R) G (fam.p R) b.val * g)
    rw [hb]
  have hmemW : ∀ lam ∈ s, aeval L pol (c lam) ∈ jointGenEigenspace
      (fam.splitComponentRepresentation R)
      (fun b : fam.positiveSplitComponent R => parameterPower F (fam.P R) lam b.val) := by
    intro lam hlam
    rw [hLb]
    exact aeval_apply_mem_of_mapsTo _ _ (fun v hv => apply_mem_jointGenEigenspace _ b hv) pol _
      (fam.mem_jointGenEigenspace_of_hasUnnormalizedExponent R ⟨n, hc lam hlam⟩)
  have hall := (iSupIndep_iff_finsetSum_eq_zero_imp_eq_zero _).mp
    (fam.iSupIndep_unnormalizedCharacterEigenspace R) s (fun lam => aeval L pol (c lam)) hmemW
    (by rw [← map_sum, ← hφR, hzeroR])
  apply hcκ
  have hgen : c κ ∈ L.maxGenEigenspace eigenvalue := by
    have h := fam.mem_jointGenEigenspace_of_hasUnnormalizedExponent R'
      ⟨n, fam.nestedPolynomialOrbitRestriction R R' hRR' κ n (c κ) (hc κ hκ)⟩
    exact (Module.End.mem_maxGenEigenspace _ _ _).mpr ((mem_jointGenEigenspace.mp h) a)
  refine eq_zero_of_aeval_apply_eq_zero_of_mem_maxGenEigenspace L pol ?_ hgen (hall κ hκ)
  simp only [pol, eval_prod, eval_pow, eval_sub, eval_X, eval_C]
  exact Finset.prod_ne_zero_iff.mpr fun j _ =>
    pow_ne_zero _ (sub_ne_zero.mpr (ha _ (Finset.mem_image_of_mem ex (Finset.mem_univ j))).symm)

end Langlands.Global
