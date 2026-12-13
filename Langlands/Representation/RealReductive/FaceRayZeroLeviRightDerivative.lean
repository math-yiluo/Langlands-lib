import Langlands.Representation.RealReductive.FaceRayZeroLeviDerivativeLimit

/-! # Right derivatives of an extracted face coefficient at regular Levi points -/

set_option autoImplicit false

noncomputable section

open Filter Polynomial
open scoped ContDiff Manifold Topology

namespace Langlands.RealReductive.CoefficientExpansion

universe u v

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
  {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G} {P₀ P : ParabolicPair R}

/-- If the original and differentiated functions have compatible face expansions,
the right derivative of an extracted coefficient at an open split point is the
extracted coefficient of the differentiated function. The original neutral degree
bound also bounds the differentiated expansion at the point. -/
def FaceRayZeroLeviRightDerivativeStatement : Prop :=
  letI := moduleNormedRing 𝔸
  letI := moduleNormedAlgebra 𝔸
  letI := R.expChartedSpace
  ∀ (hmin : P₀.IsMinimal) (h : P₀.StandardFace P)
    (E₀ : CoefficientExpansion P₀ (R.maximalCompact × R.maximalCompact))
    (E F : CoefficientExpansion P (R.maximalCompact × P.zeroLeviSubgroup × R.maximalCompact))
    (f g : G → ℂ), E₀.IsChamberExpansion f → E₀.HasFiniteLeadingExponents →
    E.IsRegrouping h E₀ → E.IsFaceExpansion f → E.HasFiniteLeadingExponents →
    F.IsFaceExpansion g → F.HasFiniteLeadingExponents →
    IsKBifiniteFunction R f → ContMDiff 𝓘(ℝ, R.lieAlgebra) 𝓘(ℝ, ℂ) ∞ f →
    ∀ (H : P.splitPart), H ∈ P.openPositiveChamber → P₀.rho (h.inclusion H) = P.rho H →
      let Q := P₀.zeroLeviMinimalPair P hmin h.splitPart_le
      let i := zeroLeviSplitInclusion hmin h
      (∀ U : Q.splitPart, P₀.rho (i U) = Q.rho U) →
      (∀ U ∈ Q.openPositiveChamber,
        ∀ᶠ r : ℝ in atTop, h.inclusion (r • H) + i U ∈ P₀.openPositiveChamber) →
      ∀ {B : Set P.ComplexDual}, B.Finite → (∀ ν ∈ B, (ν H).re = 0) →
        Set.InjOn (fun ν : P.ComplexDual => ν H) B →
        (∀ ν ∈ E.leadingExponents, (ν H).re ≤ 0) → E.neutralExponents H ⊆ B →
        (∀ ν ∈ F.leadingExponents, (ν H).re ≤ 0) → F.neutralExponents H ⊆ B →
        HasComplementarySplitDerivativeExpansions hmin h f H B →
        ∀ (k₁ k₂ : R.maximalCompact) (U : Q.splitPart), U ∈ Q.openPositiveChamber →
          ∀ X : P.zeroLevi.lieAlgebra,
            let a (s : ℝ) :=
              (k₁, (Q.splitPartExp U : P.zeroLeviSubgroup) * P.zeroLevi.exp (s • X), k₂)
            (∀ r : ℝ, HasDerivAt (fun s => normalizedFaceValue f (a s) H r)
              (normalizedFaceValue g (a 0) H r) 0) →
            ∀ d : ℕ, (∀ a', ∀ ν ∈ E.neutralExponents H, (E.rayPolynomial ν a' H).natDegree ≤ d) →
              (∀ ν ∈ F.neutralExponents H, (F.rayPolynomial ν (a 0) H).natDegree ≤ d) ∧
              ∀ μ : B, HasDerivAt (fun s => (E.rayPolynomial μ.val (a s) H).coeff d)
                ((F.rayPolynomial μ.val (a 0) H).coeff d) 0

set_option maxHeartbeats 900000 in
theorem faceRayZeroLeviRightDerivative :
    FaceRayZeroLeviRightDerivativeStatement (P₀ := P₀) (P := P) := by
  classical
  let _ := moduleNormedRing 𝔸
  let _ := moduleNormedAlgebra 𝔸
  let _ := R.expChartedSpace
  intro hmin h E₀ E F f g hch hfin₀ hreg hface hfin hgface hgfin hK hf H hH hρ Q i hρM hopen
    B hB hre hsep hle hsub hgle hgsub hsplit k₁ k₂ U hU X a hdiff d hd
  let V := compactTranslateSpace R f
  let w : V := ⟨biTranslate (k₁ : G) (k₂ : G) f,
    biTranslate_mem_compactTranslateSpace f (k₁, k₂) (mem_compactTranslateSpace f)⟩
  let value (A : V →ₗ[ℂ] (P.zeroLeviSubgroup → ℂ)) (Z : P.zeroLevi.lieAlgebra) :=
    A w ((Q.splitPartExp U : P.zeroLeviSubgroup) * P.zeroLevi.exp Z)
  let Bound (D : ℕ) := ∀ ν ∈ F.neutralExponents H, (F.rayPolynomial ν (a 0) H).natDegree ≤ D
  have hDirection (A : V →ₗ[ℂ] (P.zeroLeviSubgroup → ℂ))
      (hA : ContDiffAt ℝ 1 (value A) 0) :
      HasDerivAt (fun s : ℝ => value A (s • X)) (fderiv ℝ (value A) 0 X) 0 := by
    have hline : HasDerivAt (fun s : ℝ => s • X) X 0 := by
      simpa only [one_smul, id_eq] using (hasDerivAt_id (0 : ℝ)).smul_const X
    have hdA : HasFDerivAt (value A) (fderiv ℝ (value A) 0) ((0 : ℝ) • X) := by
      simpa only [zero_smul] using hA.differentiableAt_one.hasFDerivAt
    exact hdA.comp_hasDerivAt 0 hline
  have compare (D : ℕ) (hD : d ≤ D) (hBound : Bound D) (μ : B) :
      HasDerivAt (fun s => (E.rayPolynomial μ.val (a s) H).coeff D)
        ((F.rayPolynomial μ.val (a 0) H).coeff D) 0 := by
    obtain ⟨S, weight, L, hRecover, hL, hAll⟩ := faceRayZeroLeviDerivativeLimit hmin h E₀ E f
      hch hfin₀ hreg hface hfin hK hf H hH hρ hρM hopen hB hre hsep hle hsub hsplit μ D
        (fun a' ν hν => (hd a' ν hν).trans hD)
    obtain ⟨hLc, hAc, _, hDlim⟩ := hAll w U hU
    let A (t : ℝ) := normalizedFaceSample f H μ.val D weight t
    have hs (r : ℝ) : fderiv ℝ (value (A r)) 0 X =
        normalizedFaceTranslateSample g (a 0) H μ.val D weight r := by
      apply (hDirection (A r) (hAc r)).unique
      have hsample := hasDerivAt_normalizedFaceTranslateSample f g a H μ.val D weight r 0 hdiff
      refine hsample.congr_of_eventuallyEq (Eventually.of_forall fun s => ?_)
      exact (normalizedFaceTranslateSample_eq f k₁ k₂
        ((Q.splitPartExp U : P.zeroLeviSubgroup) * P.zeroLevi.exp (s • X)) H μ.val D weight r).symm
    have heq : fderiv ℝ (value L) 0 X = (F.rayPolynomial μ.val (a 0) H).coeff D :=
      tendsto_nhds_unique ((hDlim X).congr hs)
        (hRecover F g hgface hgfin hgle hgsub (a 0) D hBound)
    rw [← heq]
    exact (hDirection L hLc).congr_of_eventuallyEq (Eventually.of_forall fun s =>
      (hL k₁ k₂ ((Q.splitPartExp U : P.zeroLeviSubgroup) * P.zeroLevi.exp (s • X))).symm)
  have lower (D : ℕ) (hD : d ≤ D) : Bound D → Bound d := by
    induction D, hD using Nat.le_induction with
    | base => exact id
    | succ N hN ih =>
      intro hbound
      apply ih
      intro ν hν
      let μ : B := ⟨ν, hgsub hν⟩
      have hzero (s : ℝ) : (E.rayPolynomial ν (a s) H).coeff (N + 1) = 0 := by
        by_cases hmem : ν ∈ E.exponents
        · exact coeff_eq_zero_of_natDegree_lt
            ((hd (a s) ν ⟨hmem, hre ν μ.property⟩).trans_lt (Nat.lt_succ_of_le hN))
        · rw [E.rayPolynomial_eq_zero_of_notMem_exponents hmem, coeff_zero]
      have htop : (F.rayPolynomial ν (a 0) H).coeff (N + 1) = 0 :=
        (compare (N + 1) (hN.trans (Nat.le_succ N)) hbound μ).unique
          ((hasDerivAt_const (0 : ℝ) (0 : ℂ)).congr_of_eventuallyEq (Eventually.of_forall hzero))
      refine natDegree_le_iff_coeff_eq_zero.mpr fun n hn => ?_
      rcases eq_or_lt_of_le (Nat.succ_le_iff.mpr hn) with heq | hlt
      · exact heq ▸ htop
      · exact coeff_eq_zero_of_natDegree_lt ((hbound ν hν).trans_lt hlt)
  have hbound : Bound d := lower (max d F.degreeBound) (le_max_left _ _)
    (fun ν _ => (F.natDegree_rayPolynomial_le ν (a 0) H).trans (le_max_right _ _))
  exact ⟨hbound, compare d le_rfl hbound⟩

end Langlands.RealReductive.CoefficientExpansion
