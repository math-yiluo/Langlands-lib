import Langlands.Global.GeneralLinearResidualBlockSwapMatrixIntegral
import Langlands.Global.Factors.CuspidalPairEisensteinOpenCellExhaustion
import Langlands.Global.RankinSelberg.PartialEulerProductConvergence
import Mathlib.Analysis.SpecialFunctions.Log.Summable

/-! # The finite-place Euler product in the adelic block-swap integral -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory NumberField
open Langlands.GroupScheme Langlands.GroupScheme.GeneralLinear
open Langlands.GeneralLinear (twoBlockWeight)
open Langlands.Automorphic (CuspidalOperatorRealization CuspidalSpectralPresentation)
open Langlands.Automorphic.GroupSchemeFunctions
open Langlands.Global.AdelicGroupPoints
open scoped CategoryTheory.MonObj

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

universe u uQ

namespace Langlands.Global.GeneralLinearResidual

open CuspidalPairBoundaryNonvanishing (partialEulerFactor)
open CuspidalPairFunctionalEquation (HasSatakeBound residueCardinality)
open CuspidalPairEulerConvergence (eval_pairEulerPolynomial norm_spectralPoint
  two_le_residueCardinality)
open RankinSelbergGlobal (exists_hasSatakeBound_presentation
  exists_partialEulerFactor_convergence partialEulerProduct rectangleMeasure)
open CuspidalPairEisenstein (integralOutside)
open CuspidalPairEisenstein.OpenCellExhaustion

variable {F : Type u} [Field F] [NumberField F] [CompactSpace (AdeleQuotient F)]
  {r t : ℕ} {T : CuspidalOperatorRealization F r} {T' : CuspidalOperatorRealization F t}
  (D : CuspidalSpectralPresentation.{u, uQ} T) (D' : CuspidalSpectralPresentation.{u, uQ} T')
  {S : Finset (FinitePlace F)} (hD : D.exceptional ⊆ S) (hD' : D'.exceptional ⊆ S)

/-- The quotient of the partial pair Euler products at the parameter and its unit shift. -/
def partialBlockSwapScalar (s : ℂ) : ℂ :=
  partialEulerProduct D D' hD hD' s / partialEulerProduct D D' hD hD' (s + 1)

private theorem partialEulerFactor_ne_zero_of_satakeBound {A B : ℝ}
    (hA : HasSatakeBound D A) (hB : HasSatakeBound D' B)
    {s : ℂ} (hs : A + B < s.re) (v : {v : FinitePlace F // v ∉ S}) :
    partialEulerFactor D D' hD hD' v s ≠ 0 := by
  have hq : (1 : ℝ) < residueCardinality v.1 := by
    have hv := two_le_residueCardinality v.1
    exact_mod_cast (show 1 < residueCardinality v.1 by omega)
  unfold partialEulerFactor
  apply inv_ne_zero
  rw [eval_pairEulerPolynomial]
  intro hzero
  rw [Multiset.prod_eq_zero_iff] at hzero
  obtain ⟨_, hw, hw0⟩ := Multiset.mem_map.mp hzero
  obtain ⟨z, hz, rfl⟩ := Multiset.mem_map.mp hw
  rw [Multiset.mem_product] at hz
  have hα := hA v.1 (fun h => v.2 (hD h)) z.1 hz.1
  have hβ := hB v.1 (fun h => v.2 (hD' h)) z.2 hz.2
  have hlt : ‖(z.1 : ℂ) * z.2 * RankinSelberg.spectralPoint (residueCardinality v.1) s‖ < 1 := by
    rw [norm_mul, norm_mul, norm_spectralPoint]
    calc
      _ ≤ (residueCardinality v.1 : ℝ) ^ A * (residueCardinality v.1 : ℝ) ^ B *
          (residueCardinality v.1 : ℝ) ^ (-s.re) := by gcongr
      _ = (residueCardinality v.1 : ℝ) ^ (A + B - s.re) := by
        rw [← Real.rpow_add (by linarith : 0 < (residueCardinality v.1 : ℝ)),
          ← Real.rpow_add (by linarith : 0 < (residueCardinality v.1 : ℝ)), sub_eq_add_neg]
      _ < 1 := Real.rpow_lt_one_of_one_lt_of_neg hq (sub_neg.mpr hs)
  rw [sub_eq_zero] at hw0
  rw [← hw0, norm_one] at hlt
  exact (lt_irrefl _ hlt)

/-- The partial pair Euler product is nonzero on a right half-plane. -/
theorem exists_partialEulerProduct_ne_zero :
    ∃ σ : ℝ, ∀ s : ℂ, σ < s.re → partialEulerProduct D D' hD hD' s ≠ 0 := by
  obtain ⟨A, hA⟩ := exists_hasSatakeBound_presentation T D
  obtain ⟨B, hB⟩ := exists_hasSatakeBound_presentation T' D'
  obtain ⟨σ, hσ⟩ := exists_partialEulerFactor_convergence D D' hD hD'
  refine ⟨max σ (A + B), fun s hs => ?_⟩
  have hs₀ := lt_of_le_of_lt (le_max_left σ (A + B)) hs
  have hsum := (hσ s hs₀).1
  have hfactor (v : {v : FinitePlace F // v ∉ S}) :
      partialEulerFactor D D' hD hD' v s ≠ 0 :=
    partialEulerFactor_ne_zero_of_satakeBound D D' hD hD' hA hB
      (lt_of_le_of_lt (le_max_right σ (A + B)) hs) v
  have hrewrite (v : {v : FinitePlace F // v ∉ S}) :
      1 + (partialEulerFactor D D' hD hD' v s - 1) =
        partialEulerFactor D D' hD hD' v s := by ring
  have hprod := tprod_one_add_ne_zero_of_summable
    (fun v => (hrewrite v).symm ▸ hfactor v) hsum
  simpa only [hrewrite, partialEulerProduct] using hprod

/-- On a right half-plane the product of the local ratios converges to the partial
pair Euler product ratio, with nonzero denominator. -/
theorem hasProd_partialBlockSwapScalar :
    ∃ σ : ℝ, ∀ s : ℂ, σ < s.re →
      HasProd (fun v => partialEulerFactor D D' hD hD' v s /
        partialEulerFactor D D' hD hD' v (s + 1)) (partialBlockSwapScalar D D' hD hD' s) := by
  obtain ⟨σ, hσ⟩ := exists_partialEulerFactor_convergence D D' hD hD'
  obtain ⟨τ, hτ⟩ := exists_partialEulerProduct_ne_zero D D' hD hD'
  refine ⟨max σ τ, fun s hs => ?_⟩
  have hs₀ := lt_of_le_of_lt (le_max_left σ τ) hs
  have hs₁ : s.re < (s + 1).re := by simp [Complex.add_re]
  exact (hσ s hs₀).2.div₀ (hσ (s + 1) (hs₀.trans hs₁)).2
    (hτ (s + 1) (((le_max_right σ τ).trans_lt hs).trans hs₁))

variable {n : ℕ}

local notation "GLG" => GroupScheme.GeneralLinear.groupScheme (Fin n) (CommRingCat.of F)
local notation "Mat" => Matrix (Fin (t + 1)) (Fin (r + 1)) (Adeles F)

private local instance : IsAffine (GLG).X.left := isAffine_groupScheme (Fin n) (CommRingCat.of F)

private local instance : Smooth (GLG).X.hom := smoothStatement (Fin n) (CommRingCat.of F)

private local instance : MeasurableSpace Mat := borel Mat

private local instance : BorelSpace Mat := ⟨rfl⟩

set_option maxHeartbeats 850000 in
/-- Given the local scalar laws on integral-translation cosets and their Rankin–Selberg
sums, the block-swap integral is the partial pair ratio times its integral over
matrices integral outside the declared exceptional set. -/
theorem intertwiningIntegral_blockSwap_eq_partialBlockSwapScalar_mul
    (hab : (r + 1) + (t + 1) = n) (hba : (t + 1) + (r + 1) = n)
    {P U V : GroupScheme (Spec (CommRingCat.of F))}
    {p : P ⟶ GLG} (iU : U ⟶ P) (j : V ⟶ GLG)
    [IsAffine P.X.left] [IsClosedImmersion p.hom.hom.left]
    [IsAffine V.X.left] [IsClosedImmersion j.hom.hom.left]
    {K : Subgroup (AdelicGroupPoints F GLG)} (hK : IsIwasawaCompact p K)
    (hU : SubgroupFunctor.range (iU ≫ p) =
      blockUnipotent (Fin n) (CommRingCat.of F) (twoBlockWeight hab))
    (hV : SubgroupFunctor.range j =
      blockUnipotent (Fin n) (CommRingCat.of F) (twoBlockWeight hba)) :
    ∃ σ : ℝ, ∀ s : ℂ, σ < s.re →
      ∀ (φ : AdelicGroupPoints F GLG → ℂ) (lam : ComplexCharacterParameter F P)
        (g : AdelicGroupPoints F GLG)
        (c : (v : {v : FinitePlace F // v ∉ S}) → LocalQuotient r t v.1 → ℂ),
        let f := blockSwapMatrixIntegrand hab hK hba φ lam g
        Integrable f (rectangleMeasure F (t + 1) (r + 1)) →
        (∀ v, HasSum (c v) (partialEulerFactor D D' hD hD' v s /
          partialEulerFactor D D' hD hD' v (s + 1))) →
        (∀ (v : {v : FinitePlace F // v ∉ S}) (y : LocalQuotient r t v.1) (Z : Mat),
          (∀ i j, matrixComponent v.1 Z i j ∈ v.1.adicCompletionIntegers F) →
          f (localMatrix v.1 (Quotient.out y) + Z) = c v y * f Z) →
        hK.intertwiningIntegral iU j (blockSwapPoint (F := F) hab) φ lam g =
          partialBlockSwapScalar D D' hD hD' s *
            ∫ X in integralOutside F r t S, f X ∂rectangleMeasure F (t + 1) (r + 1) := by
  obtain ⟨σ, hσ⟩ := hasProd_partialBlockSwapScalar D D' hD hD'
  refine ⟨σ, ?_⟩
  intro s hs φ lam g c f hf hsum hfac
  rw [intertwiningIntegral_blockSwap_matrix hab iU j hK hba hU hV]
  let haar := rectangleMeasure F (t + 1) (r + 1)
  let : haar.IsAddLeftInvariant := inferInstanceAs
    (rectangleMeasure F (t + 1) (r + 1)).IsAddLeftInvariant
  refine integral_eq_hasProd_mul_setIntegral haar S hf (hσ s hs) fun A _ v hv => ?_
  refine setIntegral_cons_eq_mul haar A v.1 hv hf.integrableOn (hsum v) fun y Z hZ => ?_
  exact hfac v y Z (hZ v.1 hv)

end Langlands.Global.GeneralLinearResidual
