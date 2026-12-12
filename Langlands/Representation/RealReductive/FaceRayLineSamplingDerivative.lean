import Langlands.Representation.RealReductive.FaceRaySplitDerivativeLimit
import Langlands.Representation.RealReductive.NormalizedFaceSampling

/-! # Derivative limits for normalized face samples on a complementary split line -/

set_option autoImplicit false

noncomputable section

open Filter
open scoped Topology

namespace Langlands.RealReductive.CoefficientExpansion

universe u v

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
  {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G} {P₀ P : ParabolicPair R}

/-- The value of a normalized finite sample on a specified left and right
compact translate. -/
def normalizedFaceTranslateSample (f : G → ℂ)
    (a : R.maximalCompact × P.zeroLeviSubgroup × R.maximalCompact)
    (H : P.splitPart) (μ : P.ComplexDual) (d : ℕ) {S : Finset ℝ} (weight : S → ℂ) (r : ℝ) : ℂ :=
  Complex.exp (-μ H * (r : ℂ)) *
    ∑ u : S, weight u * (normalizedFaceValue f a H (r + u.val) / (↑(r + u.val) : ℂ) ^ d)

theorem normalizedFaceTranslateSample_eq (f : G → ℂ) (k₁ k₂ : R.maximalCompact)
    (m : P.zeroLeviSubgroup) (H : P.splitPart) (μ : P.ComplexDual) (d : ℕ)
    {S : Finset ℝ} (weight : S → ℂ) (r : ℝ) :
    normalizedFaceTranslateSample f (k₁, m, k₂) H μ d weight r =
      normalizedFaceSample f H μ d weight r
        ⟨biTranslate (k₁ : G) (k₂ : G) f,
          biTranslate_mem_compactTranslateSpace f (k₁, k₂) (mem_compactTranslateSpace f)⟩ m := by
  dsimp only [normalizedFaceTranslateSample, normalizedFaceSample, LinearMap.coe_mk, AddHom.coe_mk]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun u _ => ?_
  simp only [biTranslate_apply, normalizedFaceValue, mul_assoc]
  ring

theorem hasDerivAt_normalizedFaceTranslateSample (f g : G → ℂ)
    (a : ℝ → R.maximalCompact × P.zeroLeviSubgroup × R.maximalCompact)
    (H : P.splitPart) (μ : P.ComplexDual) (d : ℕ) {S : Finset ℝ} (weight : S → ℂ) (r t : ℝ)
    (hderiv : ∀ p : ℝ, HasDerivAt (fun z => normalizedFaceValue f (a z) H p)
      (normalizedFaceValue g (a t) H p) t) :
    HasDerivAt (fun z => normalizedFaceTranslateSample f (a z) H μ d weight r)
      (normalizedFaceTranslateSample g (a t) H μ d weight r) t := by
  apply HasDerivAt.const_mul
  apply HasDerivAt.fun_sum
  intro u _
  exact ((hderiv (r + u.val)).div_const _).const_mul _

/-- Fixed sample weights recover an exponent coefficient from each expansion with
neutral exponents in the specified set, whenever its degree bound holds at the
argument of the sample. -/
def RecoversFaceRayCoefficients
    (H : P.splitPart) (B : Set P.ComplexDual) (μ : B) {S : Finset ℝ} (weight : S → ℂ) : Prop :=
  ∀ (E : CoefficientExpansion P (R.maximalCompact × P.zeroLeviSubgroup × R.maximalCompact))
    (f : G → ℂ), E.IsFaceExpansion f → E.HasFiniteLeadingExponents →
    (∀ ν ∈ E.leadingExponents, (ν H).re ≤ 0) → E.neutralExponents H ⊆ B →
    ∀ a d, (∀ ν ∈ E.neutralExponents H, (E.rayPolynomial ν a H).natDegree ≤ d) →
      Tendsto (normalizedFaceTranslateSample f a H μ.val d weight) atTop
        (𝓝 ((E.rayPolynomial μ.val a H).coeff d))

/-- Common finite shifts give limits of normalized sample values and derivatives on
each complementary split line where two expansions are related by differentiation. -/
def FaceRayLineSamplingDerivativeStatement : Prop :=
  ∀ (H : P.splitPart), H ∈ P.openPositiveChamber →
    ∀ {B : Set P.ComplexDual}, B.Finite → (∀ ν ∈ B, (ν H).re = 0) →
      Set.InjOn (fun ν : P.ComplexDual => ν H) B → ∀ μ : B,
      ∃ (S : Finset ℝ) (ω : S → ℂ),
        RecoversFaceRayCoefficients H B μ ω ∧
        ∀ (h : P₀.StandardFace P)
          (E₀ : Bool → CoefficientExpansion P₀ (R.maximalCompact × R.maximalCompact))
          (E : Bool → CoefficientExpansion P
            (R.maximalCompact × P.zeroLeviSubgroup × R.maximalCompact))
          (f : Bool → G → ℂ),
          (∀ i, (E₀ i).IsChamberExpansion (f i) ∧ (E₀ i).HasFiniteLeadingExponents ∧
            (E i).IsRegrouping h (E₀ i) ∧ (E i).IsFaceExpansion (f i) ∧
            (E i).HasFiniteLeadingExponents) →
          P₀.rho (h.inclusion H) = P.rho H →
          (∀ i ν, ν ∈ (E i).leadingExponents → (ν H).re ≤ 0) →
          (∀ i, (E i).neutralExponents H ⊆ B) →
          ∀ (T Y : P₀.splitPart) (k₁ k₂ : R.maximalCompact)
            (m : ℝ → P.zeroLeviSubgroup) (s : Set ℝ), IsOpen s →
            (∀ t ∈ s, P.splitProj ((T + t • Y : P₀.splitPart) : 𝔸) = 0 ∧
              (m t : G) = (P₀.splitPartExp (T + t • Y) : G) ∧
              (∀ᶠ r : ℝ in atTop, h.inclusion (r • H) + (T + t • Y) ∈ P₀.openPositiveChamber)) →
            let a (t : ℝ) := (k₁, m t, k₂)
            (∀ r : ℝ, ContinuousOn (fun t => normalizedFaceValue (f true) (a t) H r) s) →
            (∀ (r t : ℝ), t ∈ s →
              HasDerivAt (fun z => normalizedFaceValue (f false) (a z) H r)
                (normalizedFaceValue (f true) (a t) H r) t) →
            ∀ (d : ℕ),
              (∀ t ∈ s, ∀ ν ∈ (E false).neutralExponents H,
                ((E false).rayPolynomial ν (a t) H).natDegree ≤ d) →
              let w : compactTranslateSpace R (f false) :=
                ⟨biTranslate (k₁ : G) (k₂ : G) (f false),
                  biTranslate_mem_compactTranslateSpace (f false) (k₁, k₂)
                    (mem_compactTranslateSpace (f false))⟩
              let sample (r t : ℝ) := normalizedFaceSample (f false) H μ.val d ω r w (m t)
              let c (t : ℝ) := ((E false).rayPolynomial μ.val (a t) H).coeff d
              (∀ t ∈ s, Tendsto (fun r => sample r t) atTop (𝓝 (c t))) ∧
              ∀ t ∈ s, Tendsto (fun r => deriv (sample r) t) atTop (𝓝 (deriv c t))

set_option maxHeartbeats 600000 in
theorem faceRayLineSamplingDerivative : FaceRayLineSamplingDerivativeStatement (P₀ := P₀)
    (P := P) := by
  intro H hH B hB hre hsep μ
  obtain ⟨S, ω, hsample⟩ := exists_normalizedFaceRay_samples hH hB hre hsep μ
  refine ⟨S, ω, fun _ _ => hsample, ?_⟩
  intro h E₀ E f hexp hρ hle hsub T Y k₁ k₂ m s hs hline a hf' hdiff d hd w sample c
  obtain ⟨hbounded, hder⟩ := faceRaySplitDerivativeLimit h E₀ E f hexp H T Y hH hρ
    k₁ k₂ m s hs hline hf' hdiff hB hre hsep hle hsub d hd
  let value (i : Bool) (r t : ℝ) :=
    normalizedFaceTranslateSample (f i) (a t) H μ.val d ω r
  have hvalue (r t : ℝ) : value false r t = sample r t :=
    normalizedFaceTranslateSample_eq (f false) k₁ k₂ (m t) H μ.val d ω r
  constructor
  · intro t ht
    exact (hsample (hexp false).2.2.2.1 (hexp false).2.2.2.2 (hle false) (hsub false)
      (a t) d (hd t ht)).congr (fun r => hvalue r t)
  · intro t ht
    have hsampleDeriv (r : ℝ) : HasDerivAt (sample r) (value true r t) t := by
      have hraw : HasDerivAt (value false r) (value true r t) t :=
        hasDerivAt_normalizedFaceTranslateSample (f false) (f true) a H μ.val d ω r t
          (fun p => hdiff p t ht)
      exact hraw.congr_of_eventuallyEq (Eventually.of_forall fun z => (hvalue r z).symm)
    rw [(hder μ t ht).deriv]
    exact (hsample (hexp true).2.2.2.1 (hexp true).2.2.2.2 (hle true) (hsub true)
      (a t) d (hbounded t ht)).congr (fun r => (hsampleDeriv r).deriv.symm)

end Langlands.RealReductive.CoefficientExpansion
