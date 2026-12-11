import Langlands.Analysis.AffineLineCoefficientPolynomial
import Langlands.Representation.RealReductive.FaceExpansionRayLimit
import Langlands.Representation.RealReductive.ParabolicEvaluation
import Langlands.Representation.RealReductive.RegroupedFaceRayCoefficients
import Langlands.Representation.RealReductive.ZeroLeviMinimalPair

/-! # The transverse expansion of an extracted face coefficient -/

noncomputable section

set_option autoImplicit false

open Filter Module Polynomial
open scoped BigOperators Topology

namespace Langlands.RealReductive.CoefficientExpansion

universe u v

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
  {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G} {P₀ P : ParabolicPair R}

section SplitCoordinates

variable (hmin : P₀.IsMinimal) (h : P₀.StandardFace P)

local notation "Q" => P₀.zeroLeviMinimalPair P hmin h.splitPart_le

/-- Inclusion of the complementary split component in the minimal split component. -/
def zeroLeviSplitInclusion : (Q).splitPart →ₗ[ℝ] P₀.splitPart :=
  Submodule.inclusion inf_le_left

/-- An exponent with fixed restriction to the face is determined by its restriction to
the complementary split component. -/
def zeroLeviExponentFiberEquiv (μ : P.ComplexDual) :
    {ν : P₀.ComplexDual // h.restrictExponent ν = μ} ≃ (Q).ComplexDual := by
  let L := zeroLeviSplitInclusion hmin h
  let pr : P₀.splitPart →ₗ[ℝ] P.splitPart :=
    (P.splitProj.codRestrict _ P.splitProj_mem).comp P₀.splitPart.subtype
  let prM := P₀.zeroLeviSplitProjection P hmin h.splitPart_le
  have hpr (U : P.splitPart) : pr (h.inclusion U) = U :=
    Subtype.ext (P.splitProj_of_mem U.property)
  have hprM (U : P.splitPart) : prM (h.inclusion U) = 0 := by
    apply Subtype.ext
    change (U : 𝔸) - P.splitProj U = 0
    rw [P.splitProj_of_mem U.property, sub_self]
  have hzero (T : (Q).splitPart) : pr (L T) = 0 :=
    Subtype.ext (LinearMap.mem_ker.mp T.property.2)
  have hidentity (T : (Q).splitPart) : prM (L T) = T := by
    apply Subtype.ext
    change (T : 𝔸) - P.splitProj T = T
    rw [LinearMap.mem_ker.mp T.property.2, sub_zero]
  have hsum (S : P₀.splitPart) : h.inclusion (pr S) + L (prM S) = S := by
    apply Subtype.ext
    change P.splitProj S + ((S : 𝔸) - P.splitProj S) = S
    abel
  refine {
    toFun := fun ν => (show P₀.splitPart →ₗ[ℝ] ℂ from ν.val).comp L
    invFun := fun η => ⟨(show P.splitPart →ₗ[ℝ] ℂ from μ).comp pr +
      (show (Q).splitPart →ₗ[ℝ] ℂ from η).comp prM, ?_⟩
    left_inv := ?_
    right_inv := ?_ }
  · apply DFunLike.ext
    intro U
    change μ (pr (h.inclusion U)) + η (prM (h.inclusion U)) = μ U
    rw [hpr, hprM, map_zero, add_zero]
  · intro ν
    apply Subtype.ext
    apply DFunLike.ext
    intro S
    change μ (pr S) + ν.val (L (prM S)) = ν.val S
    have he : ν.val (h.inclusion (pr S)) = μ (pr S) :=
      DFunLike.congr_fun ν.property (pr S)
    rw [← he, ← map_add, hsum]
  · intro η
    apply DFunLike.ext
    intro T
    change μ (pr (L T)) + η (prM (L T)) = η T
    rw [hzero, hidentity, map_zero, zero_add]

private theorem splitPartExp_zeroLeviSplitInclusion (T : (Q).splitPart) :
    (P₀.splitPartExp (zeroLeviSplitInclusion hmin h T) : G) =
      (((Q).splitPartExp T : P.zeroLeviSubgroup) : G) := by
  apply R.toUnits_injective
  rw [← P.zeroLevi_toUnits_apply, P₀.coe_splitPartExp, (Q).coe_splitPartExp,
    R.toUnits_exp, P.zeroLevi.toUnits_exp]
  rfl

private theorem exists_transversePolynomial
    (E₀ : CoefficientExpansion P₀ (R.maximalCompact × R.maximalCompact))
    (ν : P₀.ComplexDual) (a : R.maximalCompact × R.maximalCompact)
    (H : P.splitPart) (d : ℕ) :
    ∃ p : MvPolynomial (Fin (finrank ℝ (Q).splitPart)) ℂ, p.totalDegree ≤ E₀.degreeBound ∧
      ∀ T : (Q).splitPart, p.eval (fun i => (↑((finBasis ℝ (Q).splitPart).repr T i) : ℂ)) =
        (E₀.affineRayPolynomial ν a (zeroLeviSplitInclusion hmin h T) (h.inclusion H)).coeff d := by
  let L := zeroLeviSplitInclusion hmin h
  let b₀ := finBasis ℝ P₀.splitPart
  let bQ := finBasis ℝ (Q).splitPart
  let A (i : Fin (finrank ℝ P₀.splitPart)) : MvPolynomial (Fin (finrank ℝ (Q).splitPart)) ℂ :=
    ∑ j, MvPolynomial.C (↑(b₀.repr (L (bQ j)) i) : ℂ) * MvPolynomial.X j
  have hA (i : Fin (finrank ℝ P₀.splitPart)) : (A i).totalDegree ≤ 1 := by
    refine MvPolynomial.totalDegree_finsetSum_le fun j _ => ?_
    exact (MvPolynomial.totalDegree_mul _ _).trans (by
      rw [MvPolynomial.totalDegree_C, MvPolynomial.totalDegree_X, zero_add])
  have heval (T : (Q).splitPart) (i : Fin (finrank ℝ P₀.splitPart)) :
      (A i).eval (fun j => (↑(bQ.repr T j) : ℂ)) = (↑(b₀.repr (L T) i) : ℂ) := by
    have hs := congrArg (fun U : (Q).splitPart => (↑(b₀.repr (L U) i) : ℂ)) (bQ.sum_repr T)
    simp only [map_sum, map_smul, Finsupp.finsetSum_apply, Finsupp.smul_apply, smul_eq_mul,
      Complex.ofReal_sum, Complex.ofReal_mul] at hs
    simp only [A, map_sum, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X]
    rw [← hs]
    exact Finset.sum_congr rfl fun j _ => mul_comm _ _
  obtain ⟨p, hp, hpval⟩ := Langlands.Analysis.affineLineCoefficientPolynomial
    (E₀.polynomial ν a) A (fun i => (↑(b₀.repr (h.inclusion H) i) : ℂ)) d hA
  refine ⟨p, hp.trans (E₀.totalDegree_le ν a), fun T => ?_⟩
  simpa only [affineRayPolynomial, heval, L, b₀, bQ, MvPolynomial.coe_eval₂Hom]
    using hpval (fun j => (↑(bQ.repr T j) : ℂ))

end SplitCoordinates

private theorem affineRayPolynomial_zero_left {A : Type v} (E : CoefficientExpansion P A)
    (ν : P.ComplexDual) (a : A) (H : P.splitPart) :
    E.affineRayPolynomial ν a 0 H = E.rayPolynomial ν a H := by
  apply sub_eq_zero.mp
  have hrange := Set.infinite_range_of_injective Complex.ofReal_injective
  refine Polynomial.eq_zero_of_infinite_isRoot _ (hrange.mono ?_)
  rintro _ ⟨t, rfl⟩
  change ((E.affineRayPolynomial ν a 0 H) - E.rayPolynomial ν a H).eval (t : ℂ) = 0
  simp only [eval_sub, E.eval_affineRayPolynomial, E.eval_rayPolynomial, zero_add, sub_self]

/-- The extracted face coefficient has a chamber expansion on the complementary split
component. Its active exponents are restrictions of active exponents of the minimal
expansion in the chosen fiber. -/
def FaceRayZeroLeviExpansionStatement : Prop :=
  ∀ (hmin : P₀.IsMinimal) (h : P₀.StandardFace P)
    (E₀ : CoefficientExpansion P₀ (R.maximalCompact × R.maximalCompact))
    (E : CoefficientExpansion P (R.maximalCompact × P.zeroLeviSubgroup × R.maximalCompact))
    (f : G → ℂ), E₀.IsChamberExpansion f → E.IsRegrouping h E₀ →
    E.IsFaceExpansion f → E.HasFiniteLeadingExponents →
    ∀ (H : P.splitPart), H ∈ P.openPositiveChamber → P₀.rho (h.inclusion H) = P.rho H →
      let Q := P₀.zeroLeviMinimalPair P hmin h.splitPart_le
      let L := zeroLeviSplitInclusion hmin h
      (∀ U : Q.splitPart, P₀.rho (L U) = Q.rho U) →
      (∀ U ∈ Q.openPositiveChamber,
        ∀ᶠ r : ℝ in atTop, h.inclusion (r • H) + L U ∈ P₀.openPositiveChamber) →
      ∀ {B : Set P.ComplexDual}, B.Finite → (∀ ν ∈ B, (ν H).re = 0) →
        Set.InjOn (fun ν : P.ComplexDual => ν H) B →
        (∀ ν ∈ E.leadingExponents, (ν H).re ≤ 0) → E.neutralExponents H ⊆ B →
        ∀ (μ : B) (d : ℕ),
          (∀ a, ∀ ν ∈ E.neutralExponents H, (E.rayPolynomial ν a H).natDegree ≤ d) →
          ∀ k₁ k₂ : R.maximalCompact,
            let F (m : P.zeroLeviSubgroup) := (E.rayPolynomial μ.val (k₁, m, k₂) H).coeff d
            ∃ E_M : CoefficientExpansion Q (P.zeroLevi.maximalCompact × P.zeroLevi.maximalCompact),
              E_M.IsChamberExpansion F ∧
                ∀ η ∈ E_M.exponents, ∃ ν ∈ E₀.exponents, h.restrictExponent ν = μ.val ∧
                  ∀ U, η U = ν (L U)

set_option maxHeartbeats 600000 in
theorem faceRayZeroLeviExpansion : FaceRayZeroLeviExpansionStatement (P₀ := P₀) (P := P) := by
  classical
  intro hmin h E₀ E f hch hreg hface hfin H hH hρ Q L hρM hopen B hB hre hsep hle hsub
    μ d hd k₁ k₂ F
  let e := zeroLeviExponentFiberEquiv hmin h μ.val
  let k (a : P.zeroLevi.maximalCompact × P.zeroLevi.maximalCompact) :=
    (k₁ * P.zeroLeviCompactMap a.1, P.zeroLeviCompactMap a.2 * k₂)
  choose p hp hval using fun (η : Q.ComplexDual) a =>
    exists_transversePolynomial hmin h E₀ (e.symm η).val (k a) H d
  let E_M : CoefficientExpansion Q _ := ⟨p, E₀.degreeBound, hp⟩
  have hexp (η : Q.ComplexDual) (U : Q.splitPart) : η U = (e.symm η).val (L U) :=
    DFunLike.congr_fun (e.apply_symm_apply η).symm U
  have hpoly (η : Q.ComplexDual) (a : P.zeroLevi.maximalCompact × P.zeroLevi.maximalCompact)
      (U : Q.splitPart) :
      E_M.coefficient η a U =
        (E₀.affineRayPolynomial (e.symm η).val (k a) (L U) (h.inclusion H)).coeff d :=
    hval η a U
  have hvanish (ν : P₀.ComplexDual) (hν : ν ∉ E₀.exponents) (a : R.maximalCompact × R.maximalCompact)
      (T S : P₀.splitPart) : E₀.affineRayPolynomial ν a T S = 0 := by
    have hrange := Set.infinite_range_of_injective Complex.ofReal_injective
    refine Polynomial.eq_zero_of_infinite_isRoot _ (hrange.mono ?_)
    rintro _ ⟨t, rfl⟩
    change (E₀.affineRayPolynomial ν a T S).eval (t : ℂ) = 0
    rw [E₀.eval_affineRayPolynomial]
    by_contra hn
    exact hν ⟨a, T + t • S, hn⟩
  refine ⟨E_M, ?_, ?_⟩
  · intro U hU a
    let m : P.zeroLeviSubgroup := Q.splitPartExp U
    let m' : P.zeroLeviSubgroup := (a.1 : P.zeroLeviSubgroup) * m * (a.2 : P.zeroLeviSubgroup)
    have hvalues (r : ℝ) :
        normalizedFaceValue f ((k a).1, m, (k a).2) H r =
          normalizedFaceValue f (k₁, m', k₂) H r := by
      let z : P.leviSubgroup := ⟨((a.1 : P.zeroLeviSubgroup) : G), a.1.val.property.1⟩
      have hc : Commute (z : G) (P.splitPartExp (r • H) : G) :=
        (P.commute_splitPartExp z (r • H)).map P.leviSubgroup.subtype
      have hg :
          ((k a).1 : G) * P.splitPartExp (r • H) * (m : G) * ((k a).2 : G) =
            (k₁ : G) * P.splitPartExp (r • H) * (m' : G) * (k₂ : G) := by
        change ((k₁ : G) * (z : G)) * P.splitPartExp (r • H) * (m : G) *
            (((a.2 : P.zeroLeviSubgroup) : G) * (k₂ : G)) =
          (k₁ : G) * P.splitPartExp (r • H) *
            ((z : G) * (m : G) * ((a.2 : P.zeroLeviSubgroup) : G)) * (k₂ : G)
        rw [mul_assoc (k₁ : G) (z : G), hc.eq]
        simp only [mul_assoc]
      simp only [normalizedFaceValue, hg]
    obtain ⟨S, w, hsample⟩ := exists_normalizedFaceRay_samples hH hB hre hsep μ
    have hlim₁ := hsample hface hfin hle hsub ((k a).1, m, (k a).2) d (hd _)
    have hlim₂ := hsample hface hfin hle hsub (k₁, m', k₂) d (hd _)
    simp_rw [hvalues] at hlim₁
    have hcoeff : (E.rayPolynomial μ.val ((k a).1, m, (k a).2) H).coeff d = F m' :=
      tendsto_nhds_unique hlim₁ hlim₂
    have hterms := regroupedFaceRayCoefficients h E₀ E f hch hreg H (L U) hρ
      (LinearMap.mem_ker.mp U.property.2) (hopen U hU) (k a).1 (k a).2 m
      (splitPartExp_zeroLeviSplitInclusion hmin h U).symm μ.val d
    have hterm (η : Q.ComplexDual) :
        E_M.term η a U =
          Complex.exp ((e.symm η).val (L U) - (P₀.rho (L U) : ℂ)) *
            (E₀.affineRayPolynomial (e.symm η).val (k a) (L U) (h.inclusion H)).coeff d := by
      rw [term, hpoly, hexp η U, hρM U, mul_comm]
    constructor
    · simpa only [hterm, Function.comp_def] using e.symm.summable_iff.mpr hterms.1
    · change HasSum (fun η => E_M.term η a U) (F m')
      rw [← hcoeff, ← affineRayPolynomial_zero_left]
      simpa only [hterm, Function.comp_def] using e.symm.hasSum_iff.mpr hterms.2
  · intro η hη
    obtain ⟨a, T, hT⟩ := hη
    refine ⟨(e.symm η).val, ?_, (e.symm η).property, hexp η⟩
    by_contra hn
    apply hT
    rw [hpoly, hvanish _ hn, coeff_zero]

end Langlands.RealReductive.CoefficientExpansion
