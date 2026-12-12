import Langlands.Representation.RealReductive.FaceExpansionRayLimit

/-! # Vanishing of neutral polynomials from decay of a normalized ray -/

open Filter Polynomial
open scoped Topology

set_option autoImplicit false

namespace Langlands.RealReductive.CoefficientExpansion

universe u v

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
  {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G} {P : ParabolicPair R}

private abbrev FaceParameters (P : ParabolicPair R) :=
  R.maximalCompact × P.zeroLeviSubgroup × R.maximalCompact

private theorem tendsto_weighted_shifts_zero {g : ℝ → ℂ} (hg : Tendsto g atTop (𝓝 0))
    (z : ℂ) (hz : z.re = 0) (d : ℕ) {S : Finset ℝ} (w : S → ℂ) :
    Tendsto (fun t : ℝ => Complex.exp (z * (t : ℂ)) *
      ∑ j : S, w j * (g (t + j.val) / (↑(t + j.val) : ℂ) ^ d)) atTop (𝓝 0) := by
  have hInv : Tendsto (fun t : ℝ => (t : ℂ)⁻¹) atTop (𝓝 0) := by
    simpa only [Function.comp_def, Complex.ofReal_inv, Complex.ofReal_zero] using
      (Complex.continuous_ofReal.tendsto 0).comp tendsto_inv_atTop_zero
  have h (j : S) : Tendsto (fun t : ℝ => w j * (g (t + j.val) / (↑(t + j.val) : ℂ) ^ d))
      atTop (𝓝 0) := by
    have ht := tendsto_atTop_add_const_right atTop j.val tendsto_id
    have ht' := ((hg.comp ht).mul ((hInv.comp ht).pow d)).const_mul (w j)
    simpa only [Function.comp_def, id_eq, div_eq_mul_inv, inv_pow, zero_mul, mul_zero] using ht'
  have ht := tendsto_finsetSum (Finset.univ : Finset S) fun j _ => h j
  rw [Finset.sum_const_zero] at ht
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  simpa [norm_mul, Complex.norm_exp, Complex.mul_re, hz] using
    tendsto_zero_iff_norm_tendsto_zero.mp ht

/-- If the normalized coefficient tends to zero on a separating ray,
all of its neutral ray polynomials vanish at the chosen arguments. -/
def FaceRayVanishingStatement : Prop :=
  ∀ (E : CoefficientExpansion P (FaceParameters P)) (f : G → ℂ),
    E.IsFaceExpansion f → E.HasFiniteLeadingExponents →
    ∀ (H : P.splitPart), H ∈ P.openPositiveChamber →
      (∀ ν ∈ E.leadingExponents, (ν H).re ≤ 0) →
      Set.InjOn (fun ν : P.ComplexDual => ν H) (E.neutralExponents H) →
      ∀ a : FaceParameters P, Tendsto (normalizedFaceValue f a H) atTop (𝓝 0) →
        ∀ ν ∈ E.neutralExponents H, E.rayPolynomial ν a H = 0

set_option maxHeartbeats 600000 in
theorem faceRayVanishing : FaceRayVanishingStatement (P := P) := by
  intro E f hE hfin H hH hle hsep a hzero
  let B := E.neutralExponents H
  have hB := (E.finite_neutralExponents_and_realPart_gap hfin hH hle).1
  have hre (ν : P.ComplexDual) (hν : ν ∈ B) : (ν H).re = 0 := hν.2
  let Bound (D : ℕ) := ∀ ν ∈ B, (E.rayPolynomial ν a H).natDegree ≤ D
  have htop (D : ℕ) (hD : Bound D) (ν : P.ComplexDual) (hν : ν ∈ B) :
      (E.rayPolynomial ν a H).coeff D = 0 := by
    let μ : B := ⟨ν, hν⟩
    obtain ⟨S, w, hsample⟩ := exists_normalizedFaceRay_samples hH hB hre hsep μ
    exact tendsto_nhds_unique (hsample hE hfin hle (Set.Subset.rfl : B ⊆ B) a D hD)
      (tendsto_weighted_shifts_zero hzero (-ν H) (by simp only [Complex.neg_re, hre ν hν, neg_zero]) D w)
  have lower (D : ℕ) : Bound D → Bound 0 := by
    induction D with
    | zero => exact id
    | succ D ih =>
      intro hbound
      apply ih
      intro ν hν
      refine natDegree_le_iff_coeff_eq_zero.mpr fun k hk => ?_
      rcases eq_or_lt_of_le (Nat.succ_le_iff.mpr hk) with heq | hlt
      · exact heq ▸ htop (D + 1) hbound ν hν
      · exact coeff_eq_zero_of_natDegree_lt ((hbound ν hν).trans_lt hlt)
  have hbase := lower E.degreeBound (fun ν _ => E.natDegree_rayPolynomial_le ν a H)
  intro ν hν
  ext k
  rw [coeff_zero]
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · exact htop 0 hbase ν hν
  · exact coeff_eq_zero_of_natDegree_lt ((hbase ν hν).trans_lt hk)

end Langlands.RealReductive.CoefficientExpansion
