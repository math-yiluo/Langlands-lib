import Langlands.Covering.CentralCoverNestedSplitSections
import Langlands.Covering.CentralCoverRelativeCuspidalConstantTerm
import Langlands.Global.AdelicCuspidalExponentBoundednessProof

/-! Vanishing of a negative constant-term exponent sum by boundedness on fibres. -/

noncomputable section

open AlgebraicGeometry CategoryTheory MeasureTheory Set TensorProduct Multiplicative Polynomial
open scoped Classical CategoryTheory.MonObj

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Covering.CentralCover.CoverStandardRadicalLifts

open Langlands.GroupScheme Langlands.GroupScheme.RealTorusSpace Langlands.Global
open Langlands.Automorphic.GroupSchemeFunctions
open AdelicGroupPoints AdelicSubgroupPoints StandardParabolicFamily StandardConstantTerm PositiveRealTorus

universe u v

variable {F : Type u} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  {fam : StandardParabolicFamily F G} {E : Type v} [Group E] [TopologicalSpace E]
  [IsTopologicalGroup E] {π : E →* AdelicGroupPoints F G}
  {σ : AdelicGroupPoints.rationalSubgroup F G →* E} (j : CoverStandardRadicalLifts fam π σ)
  {K : Subgroup (AdelicGroupPoints F G)} {Q R : StandardIndex F G fam.i fam.ν}
  (hQR : Q ≤ R) (hKR : IsIwasawaCompact (fam.p R) K)
  (sQ : CoverPositiveSplitSection fam π Q) (β : relativeRoots fam.i)
  (S : Finset (ComplexCharacterParameter F (fam.P Q)))
  (parts : ComplexCharacterParameter F (fam.P Q) → E → ℂ) (f : E → ℂ)

local notation "A" => AdelicGroupPoints F G
local notation "Λ" => ComplexCharacterParameter F (fam.P Q)
local notation "U" => standardUnipotent fam.i fam.ν Q.val
local notation "X" => AdelicSubgroupPoints.RationalQuotient F G U

/-- If a function is bounded on every fibre of the larger parabolic's height,
its smaller constant term vanishes when all occurring exponents are negative
on a simple coroot of the larger Levi. -/
def CoverNegativeExponentVanishingStatement : Prop :=
  have := hQR
  have := ‹IsTopologicalGroup E›
  β.val ∈ R.val →
  j.constantTerm Q f = ∑ mu ∈ S, parts mu →
  (∀ mu ∈ S, HasCoverSplitExponent sQ.lift mu (parts mu)) →
  (∀ mu ∈ S, parts mu ≠ 0 →
    pair fam.T (fam.realExponent Q mu) ((1 : ℝ) ⊗ₜ[ℤ] fam.coroots.coroot β) < 0) →
  (∀ H₀ : RealCharacterDual F (fam.P R), ∃ C : ℝ, 0 ≤ C ∧ ∀ x : E,
    hKR.height (π x) = H₀ → ‖f x‖ ≤ C) →
  j.constantTerm Q f = 0

set_option maxHeartbeats 3200000 in
theorem coverNegativeExponentVanishing : j.CoverNegativeExponentVanishingStatement hQR hKR sQ β S parts f := by
  intro hβR hsum hExp hneg hBound
  obtain ⟨w, hwQ, hwR, hwβ, _⟩ := fam.exists_corootProjection hQR β hβR
  let H₀ := realCharacterDualMap F fam.T.toGrp (fam.P Q) (fam.torus Q ≫ fam.l Q) (cocharacterFunctional w)
  let c (r : ℝ) := sQ.lift (ofAdd (r • H₀))
  have hcHeight (r : ℝ) (x : E) : hKR.height (π (c r * x)) = hKR.height (π x) := by
    obtain ⟨a, t, hat, ht⟩ := fam.exists_positiveSplitComponent_torus_log Q (Submodule.smul_mem _ r hwQ)
    have hb := fam.eq_map_torus_of_map_eq hat
    have halog : characterLog F (fam.P Q) a.val = r • H₀ := by
      rw [hb, characterLog_map, ht, cocharacterFunctional_smul, map_smul]
    have hproj : π (c r) = map F fam.T.toGrp G fam.i t := by
      change π (sQ.lift (ofAdd (r • H₀))) = _
      rw [sQ.projects, ← halog, sQ.inv_log _ a.property]
      exact hat
    let m := map F fam.T.toGrp (fam.M R) (fam.torus R) t
    have hnorm (φ : Vstar fam.T) (hφ : φ ∈ corootAnnihilator fam.i fam.coroots R.val) :
        pair fam.T φ (r • w) = 0 := by rw [map_smul, hwR φ hφ, smul_zero]
    have hm : m ∈ normOneSubgroup F (fam.M R) := fam.map_torus_mem_normOneSubgroup R ht hnorm
    have hmap : map F (fam.M R) G (fam.l R ≫ fam.p R) m = π (c r) := by
      rw [hproj, ← fam.torus_comp R]
      exact (map_comp_apply_of_hom (fam.torus R) t).symm
    rw [map_mul, ← hmap, fam.height_leviNormOne_mul R hKR hm]
  let T := S.filter fun mu => parts mu ≠ 0
  let z (mu : Λ) := complexParameterPairing F (fam.P Q) mu H₀
  have hre (mu : Λ) (hm : mu ∈ T) : (z mu).re < 0 := by
    have he := re_complexParameterPairing_cocharacterFunctional (fam.torus Q ≫ fam.l Q) mu w
    change (z mu).re = pair fam.T (fam.realExponent Q mu) w at he
    rw [he, hwβ _ (fam.realExponent_mem_corootAnnihilator Q mu)]
    exact hneg mu (Finset.mem_filter.mp hm).1 (Finset.mem_filter.mp hm).2
  have hsum' : j.constantTerm Q f = ∑ mu ∈ T, parts mu := by
    rw [hsum]
    exact (Finset.sum_filter_of_ne (fun mu _ hne => by
      by_contra hzero
      exact hne hzero)).symm
  funext x
  obtain ⟨C, hC, hBx⟩ := hBound (hKR.height (π x))
  have hct (r : ℝ) : ‖j.constantTerm Q f (c r * x)‖ ≤ C := by
    let : IsClosed (adelicPoints F G U : Set A) := isClosed_adelicPoints_standardUnipotent F G fam.i fam.ν Q.val
    let : CompactSpace X := compactSpace_standardUnipotent F G fam.i fam.ν
      fam.connectedReductive fam.maximalSplit fam.generic Q.val Q.property
    let : IsProbabilityMeasure (normalizedRationalQuotientHaarMeasure F G U) :=
      normalizedRationalQuotientHaarMeasure_isProbabilityMeasure F G U
    change ‖∫ y : X, f (j.lift Q (Quotient.out y) * (c r * x))
      ∂normalizedRationalQuotientHaarMeasure F G U‖ ≤ C
    have hpoint (y : X) : ‖f (j.lift Q (Quotient.out y) * (c r * x))‖ ≤ C := by
      apply hBx
      rw [map_mul, (j.isLift Q).lift]
      rw [fam.height_radical_mul hQR hKR ?_, hcHeight]
      rw [fam.range_radical_eq_standardUnipotent Q]
      exact (Quotient.out y).property
    exact (norm_integral_le_of_norm_le_const (Filter.Eventually.of_forall hpoint)).trans_eq (by simp)
  have hpoly (mu : Λ) (hm : mu ∈ T) : ∃ q : ℂ[X], ∀ r : ℝ,
      parts mu (c r * x) * Complex.exp (-(r * z mu)) = q.eval (r : ℂ) := by
    obtain ⟨n, hn⟩ := hExp mu (Finset.mem_filter.mp hm).1
    obtain ⟨q, _, hq⟩ := Langlands.Analysis.exists_polynomial_natDegree_le_eval_smul (hn x) H₀
    refine ⟨q, fun r => ?_⟩
    rw [← hq]
    simp only [c, z, map_smul, Complex.real_smul]
  choose! p hp using hpoly
  have hline (r : ℝ) : j.constantTerm Q f (c r * x) = Langlands.Analysis.expPolynomial T z p r := by
    rw [hsum', Finset.sum_apply]
    unfold Langlands.Analysis.expPolynomial
    refine Finset.sum_congr rfl fun mu hm => ?_
    rw [← hp mu hm, ← mul_assoc, mul_comm (Complex.exp _) (parts mu _), mul_assoc,
      ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, mul_one]
  have hZero := Langlands.Analysis.expPolynomial_eq_zero_of_bounded T z hre p
    ⟨C, fun r => by rw [← hline]; exact hct r⟩ 0
  rw [← hline, show c 0 = 1 by simp [c, ofAdd_zero], one_mul] at hZero
  exact hZero

end Langlands.Covering.CentralCover.CoverStandardRadicalLifts
