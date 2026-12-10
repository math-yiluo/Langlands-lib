import Langlands.BaseChange.TraceDistributionHaarScaling
import Langlands.TraceFormula.CyclicInductionLocalMatching
import Langlands.Representation.RealReductive.UnitaryEulerPoincareAssociationStatement

noncomputable section

namespace Langlands.RealReductive.UnitaryEulerPoincare

open Langlands.Shimura Langlands.Shimura.ClozelRealPlace Langlands.Archimedean Langlands.TraceFormula
  MeasureTheory

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance] ClozelRealPlace.complexGroup_borelSpace
  ClozelRealPlace.quotientMeasurableSpace ClozelRealPlace.quotient_borelSpace

set_option autoImplicit false

/-- Twisted orbital integrals are homogeneous: `O_{δθ}(a f) = a O_{δθ}(f)`. -/
theorem twistedOrbitalIntegral_const_mul {G : Type*} [Group G] {F : Type*} [FunLike F G G]
    [MonoidHomClass F G G] (θ : F) (δ : G)
    [MeasurableSpace (Langlands.Induction.LeftQuotient (twistedCentralizer θ δ))]
    (ν : Measure (Langlands.Induction.LeftQuotient (twistedCentralizer θ δ))) (a : ℂ) (f : G → ℂ) :
    twistedOrbitalIntegral θ δ ν (fun g => a * f g) = a * twistedOrbitalIntegral θ δ ν f :=
  Langlands.BaseChange.twistedOrbitalIntegral_const_smul θ δ ν a f

/-- **Assembly of the association.** From the conjugation invariance of regularity and
ellipticity, the existence of unitary and norm representatives of regular elliptic points,
the centralizer masses `c (2π)^n`, the class counts `binom(n, p)` and `2^n`, the integrability
of the orbit functions and a sign `ε = ±1` with `trG δ = ε trU γ` whenever `N δ` is conjugate
to `γ`, the functions `ε (-1)^{pq} 2^{-n} φ^EP` and `(-1)^{pq} binom(n, p)⁻¹ f^EP` satisfy the three
conclusions of `UnitaryEulerPoincareAssociationStatement`. -/
theorem assembly {n : ℕ} (p : ℕ) (hp : p ≤ n) (σ : AlgebraInvolution ℝ (MatrixAlgebra n))
    (μG : Measure (ComplexGroup n)) (μU : Measure σ.unitary)
    (hconj : ∀ g g' : ComplexGroup n, IsConj g g' →
      (ClozelRealPlace.IsRegular g ↔ ClozelRealPlace.IsRegular g') ∧
        (IsElliptic g ↔ IsElliptic g'))
    (hellU : ∀ g : ComplexGroup n, ClozelRealPlace.IsRegular g → IsElliptic g →
      ∃ t : σ.unitary, IsConj g (t : ComplexGroup n))
    (hellN : ∀ g : ComplexGroup n, ClozelRealPlace.IsRegular g → IsElliptic g →
      ∃ δ : ComplexGroup n, IsConj (σ.twistedNorm δ) g)
    (hmassU : ∀ γ : σ.unitary, ClozelRealPlace.IsRegular (γ : ComplexGroup n) →
      IsElliptic (γ : ComplexGroup n) →
      ∀ (c : ℝ) (O : OrbitMeasures μU (twistedCentralizer (MonoidHom.id σ.unitary) γ)
          (fun u => ((u : ComplexGroup n) : MatrixAlgebra n))
          (unitaryCentralizerLie σ ((γ : ComplexGroup n) : MatrixAlgebra n)) c),
        (O.centralizer Set.univ).toReal = c * (2 * Real.pi) ^ n ∧ 0 < c)
    (hmassG : ∀ δ : ComplexGroup n, ClozelRealPlace.IsRegular (σ.twistedNorm δ) →
      IsElliptic (σ.twistedNorm δ) →
      ∀ (c : ℝ) (O : OrbitMeasures μG (twistedCentralizer σ.inverseUnits δ)
          (fun g => (g : MatrixAlgebra n)) (twistedCentralizerLie σ δ) c),
        (O.centralizer Set.univ).toReal = c * (2 * Real.pi) ^ n ∧ 0 < c)
    (hcountU : ∀ γ : σ.unitary, ClozelRealPlace.IsRegular (γ : ComplexGroup n) →
      IsElliptic (γ : ComplexGroup n) → ∀ (c : ℝ) (M : UnitaryStableClass σ μU γ c),
        M.size = n.choose p)
    (hcountG : ∀ δ : ComplexGroup n, ClozelRealPlace.IsRegular (σ.twistedNorm δ) →
      IsElliptic (σ.twistedNorm δ) → ∀ (c : ℝ) (M : TwistedStableClass σ μG δ c),
        M.size = 2 ^ n)
    (hintU : ∀ h : σ.unitary → ℂ, Continuous h → HasCompactSupport h →
      ∀ γ : σ.unitary, ClozelRealPlace.IsRegular (γ : ComplexGroup n) → ∀ (c : ℝ)
      (O : OrbitMeasures μU (twistedCentralizer (MonoidHom.id σ.unitary) γ)
        (fun u => ((u : ComplexGroup n) : MatrixAlgebra n))
        (unitaryCentralizerLie σ ((γ : ComplexGroup n) : MatrixAlgebra n)) c),
      Integrable (twistedOrbitFunction (MonoidHom.id σ.unitary) γ h) O.quotient)
    (hintG : ∀ h : ComplexGroup n → ℂ, Continuous h → HasCompactSupport h →
      ∀ δ : ComplexGroup n, ClozelRealPlace.IsRegular (σ.twistedNorm δ) → ∀ (c : ℝ)
      (O : OrbitMeasures μG (twistedCentralizer σ.inverseUnits δ)
        (fun g => (g : MatrixAlgebra n)) (twistedCentralizerLie σ δ) c),
      Integrable (twistedOrbitFunction σ.inverseUnits δ h) O.quotient)
    (trG : ComplexGroup n → ℂ) (trU : σ.unitary → ℂ) (ε : ℂ) (hε : ε = 1 ∨ ε = -1)
    (hsign : ∀ (δ : ComplexGroup n) (γ : σ.unitary),
      IsConj (σ.twistedNorm δ) (γ : ComplexGroup n) → trG δ = ε * trU γ)
    (φEP : ComplexGroup n → ℂ) (fEP : σ.unitary → ℂ)
    (hφc : Continuous φEP) (hφs : HasCompactSupport φEP)
    (hfc : Continuous fEP) (hfs : HasCompactSupport fEP)
    (hL2 : ∀ δ : ComplexGroup n, ClozelRealPlace.IsRegular (σ.twistedNorm δ) →
        ¬ IsElliptic (σ.twistedNorm δ) →
        ∀ (c : ℝ) (O : OrbitMeasures μG (twistedCentralizer σ.inverseUnits δ)
          (fun g => (g : MatrixAlgebra n)) (twistedCentralizerLie σ δ) c),
        twistedOrbitalIntegral σ.inverseUnits δ O.quotient φEP = 0)
    (hL3 : ∀ δ : ComplexGroup n, ClozelRealPlace.IsRegular (σ.twistedNorm δ) →
        IsElliptic (σ.twistedNorm δ) →
        ∀ (c : ℝ) (O : OrbitMeasures μG (twistedCentralizer σ.inverseUnits δ)
          (fun g => (g : MatrixAlgebra n)) (twistedCentralizerLie σ δ) c),
        ((O.centralizer Set.univ).toReal : ℂ) *
            twistedOrbitalIntegral σ.inverseUnits δ O.quotient φEP = trG δ)
    (hE2 : ∀ γ : σ.unitary, ClozelRealPlace.IsRegular (γ : ComplexGroup n) →
        ¬ IsElliptic (γ : ComplexGroup n) →
        ∀ (c : ℝ) (O : OrbitMeasures μU (twistedCentralizer (MonoidHom.id σ.unitary) γ)
          (fun u => ((u : ComplexGroup n) : MatrixAlgebra n))
          (unitaryCentralizerLie σ ((γ : ComplexGroup n) : MatrixAlgebra n)) c),
        orbitalIntegral γ O.quotient fEP = 0)
    (hE3 : ∀ γ : σ.unitary, ClozelRealPlace.IsRegular (γ : ComplexGroup n) →
        IsElliptic (γ : ComplexGroup n) →
        ∀ (c : ℝ) (O : OrbitMeasures μU (twistedCentralizer (MonoidHom.id σ.unitary) γ)
          (fun u => ((u : ComplexGroup n) : MatrixAlgebra n))
          (unitaryCentralizerLie σ ((γ : ComplexGroup n) : MatrixAlgebra n)) c),
        ((O.centralizer Set.univ).toReal : ℂ) * orbitalIntegral γ O.quotient fEP = trU γ) :
    IsAssociated σ μG μU
        (fun g => ε * (-1 : ℂ) ^ (p * (n - p)) * ((2 : ℂ) ^ n)⁻¹ * φEP g)
        (fun u => (-1 : ℂ) ^ (p * (n - p)) / (n.choose p : ℂ) * fEP u) ∧
      HasEllipticTwistedOrbitalIntegrals σ μG
        (fun g => ε * (-1 : ℂ) ^ (p * (n - p)) * ((2 : ℂ) ^ n)⁻¹ * φEP g) ∧
      ∀ δ : ComplexGroup n, ClozelRealPlace.IsRegular (σ.twistedNorm δ) →
        IsElliptic (σ.twistedNorm δ) →
        ∀ (c : ℝ) (O : OrbitMeasures μG (twistedCentralizer σ.inverseUnits δ)
          (fun g => (g : MatrixAlgebra n)) (twistedCentralizerLie σ δ) c)
          (M : TwistedStableClass σ μG δ c),
        twistedOrbitalIntegral σ.inverseUnits δ O.quotient
            (fun g => ε * (-1 : ℂ) ^ (p * (n - p)) * ((2 : ℂ) ^ n)⁻¹ * φEP g) =
          ((2 : ℂ) ^ n)⁻¹ * M.stableOrbitalIntegral
            (fun g => ε * (-1 : ℂ) ^ (p * (n - p)) * ((2 : ℂ) ^ n)⁻¹ * φEP g) := by
  set s : ℂ := (-1 : ℂ) ^ (p * (n - p)) with hs_def
  set N : ℂ := (n.choose p : ℂ) with hN_def
  have hN : N ≠ 0 := by
    rw [hN_def]; exact_mod_cast (Nat.choose_pos hp).ne'
  have h2 : (2 : ℂ) ^ n ≠ 0 := pow_ne_zero _ two_ne_zero
  have hεne : ε ≠ 0 := by rcases hε with rfl | rfl <;> norm_num
  have hεε : ε * ε = 1 := by rcases hε with rfl | rfl <;> norm_num
  have hmne : ∀ c : ℝ, 0 < c → ((c * (2 * Real.pi) ^ n : ℝ) : ℂ) ≠ 0 := fun c hc =>
    Complex.ofReal_ne_zero.mpr (mul_ne_zero hc.ne' (pow_ne_zero _ (by positivity)))
  -- the values of the orbital integrals at elliptic points
  have vU : ∀ γ : σ.unitary, ClozelRealPlace.IsRegular (γ : ComplexGroup n) →
      IsElliptic (γ : ComplexGroup n) →
      ∀ (c : ℝ) (O : OrbitMeasures μU (twistedCentralizer (MonoidHom.id σ.unitary) γ)
          (fun u => ((u : ComplexGroup n) : MatrixAlgebra n))
          (unitaryCentralizerLie σ ((γ : ComplexGroup n) : MatrixAlgebra n)) c),
        orbitalIntegral γ O.quotient (fun u => s / N * fEP u) =
          s / N * (trU γ / ((c * (2 * Real.pi) ^ n : ℝ) : ℂ)) := by
    intro γ hr he c O
    obtain ⟨hm, hc⟩ := hmassU γ hr he c O
    have h3 := hE3 γ hr he c O
    rw [hm] at h3
    rw [Langlands.TraceFormula.orbitalIntegral_const_mul]
    congr 1
    exact eq_div_of_mul_eq (hmne c hc) (by rw [mul_comm]; exact h3)
  have vG : ∀ δ : ComplexGroup n, ClozelRealPlace.IsRegular (σ.twistedNorm δ) →
      IsElliptic (σ.twistedNorm δ) →
      ∀ (c : ℝ) (O : OrbitMeasures μG (twistedCentralizer σ.inverseUnits δ)
          (fun g => (g : MatrixAlgebra n)) (twistedCentralizerLie σ δ) c),
        twistedOrbitalIntegral σ.inverseUnits δ O.quotient
            (fun g => ε * s * ((2 : ℂ) ^ n)⁻¹ * φEP g) =
          ε * s * ((2 : ℂ) ^ n)⁻¹ * (trG δ / ((c * (2 * Real.pi) ^ n : ℝ) : ℂ)) := by
    intro δ hr he c O
    obtain ⟨hm, hc⟩ := hmassG δ hr he c O
    have h3 := hL3 δ hr he c O
    rw [hm] at h3
    rw [twistedOrbitalIntegral_const_mul]
    congr 1
    exact eq_div_of_mul_eq (hmne c hc) (by rw [mul_comm]; exact h3)
  -- the twisted traces are constant on stable classes with elliptic norm
  have trG_eq : ∀ δ δ' : ComplexGroup n, ClozelRealPlace.IsRegular (σ.twistedNorm δ) →
      IsElliptic (σ.twistedNorm δ) → IsConj (σ.twistedNorm δ) (σ.twistedNorm δ') →
      trG δ = trG δ' := by
    intro δ δ' hr he hδδ'
    obtain ⟨t, ht⟩ := hellU _ hr he
    rw [hsign δ t ht, hsign δ' t (hδδ'.symm.trans ht)]
  have hEll : HasEllipticTwistedOrbitalIntegrals σ μG
      (fun g => ε * s * ((2 : ℂ) ^ n)⁻¹ * φEP g) := by
    intro δ hr
    refine ⟨fun he c O => ?_, fun he δ' hδδ' c O O' => ?_⟩
    · rw [twistedOrbitalIntegral_const_mul, hL2 δ hr he c O, mul_zero]
    · have hr' := (hconj _ _ hδδ').1.mp hr
      have he' := (hconj _ _ hδδ').2.mp he
      rw [vG δ hr he c O, vG δ' hr' he' c O', trG_eq δ δ' hr he hδδ']
  refine ⟨?_, hEll, ?_⟩
  · refine ⟨?_, ?_, ?_, ?_⟩
    · intro γ hr c O
      exact hintU _ (continuous_const.mul hfc) (hfs.mul_left) γ hr c O
    · intro δ hr c O
      exact hintG _ (continuous_const.mul hφc) (hφs.mul_left) δ hr c O
    · intro γ hr c M
      refine ⟨fun hnot => ?_, fun δ hδγ M' => ?_⟩
      · by_cases he : IsElliptic (γ : ComplexGroup n)
        · obtain ⟨δ, hδ⟩ := hellN _ hr he
          exact absurd hδ (hnot δ)
        · unfold UnitaryStableClass.stableOrbitalIntegral
          refine Finset.sum_eq_zero fun i _ => ?_
          have hc := hconj _ _ (M.stablyConjugate i)
          rw [Langlands.TraceFormula.orbitalIntegral_const_mul,
            hE2 _ (hc.1.mp hr) (fun h => he (hc.2.mpr h)) c (M.orbit i), mul_zero]
      · have hrδ : ClozelRealPlace.IsRegular (σ.twistedNorm δ) := (hconj _ _ hδγ).1.mpr hr
        by_cases he : IsElliptic (γ : ComplexGroup n)
        · have heδ : IsElliptic (σ.twistedNorm δ) := (hconj _ _ hδγ).2.mpr he
          unfold UnitaryStableClass.stableOrbitalIntegral TwistedStableClass.stableOrbitalIntegral
          have hU : ∀ i, orbitalIntegral (M.representatives i) (M.orbit i).quotient
              (fun u => s / N * fEP u) =
                s / N * (trU γ / ((c * (2 * Real.pi) ^ n : ℝ) : ℂ)) := by
            intro i
            have hc := hconj _ _ (M.stablyConjugate i)
            rw [vU _ (hc.1.mp hr) (hc.2.mp he) c (M.orbit i)]
            have h1 := hsign δ (M.representatives i) (hδγ.trans (M.stablyConjugate i))
            have h2 := hsign δ γ hδγ
            rw [h1] at h2
            rw [mul_left_cancel₀ hεne h2]
          have hG : ∀ j, twistedOrbitalIntegral σ.inverseUnits (M'.representatives j)
              (M'.orbit j).quotient (fun g => ε * s * ((2 : ℂ) ^ n)⁻¹ * φEP g) =
                s * ((2 : ℂ) ^ n)⁻¹ * (trU γ / ((c * (2 * Real.pi) ^ n : ℝ) : ℂ)) := by
            intro j
            have hc := hconj _ _ (M'.stablyConjugate j)
            rw [vG _ (hc.1.mp hrδ) (hc.2.mp heδ) c (M'.orbit j),
              hsign (M'.representatives j) γ ((M'.stablyConjugate j).symm.trans hδγ)]
            calc ε * s * ((2 : ℂ) ^ n)⁻¹ * (ε * trU γ / ((c * (2 * Real.pi) ^ n : ℝ) : ℂ))
                = (ε * ε) * s * ((2 : ℂ) ^ n)⁻¹ * (trU γ / ((c * (2 * Real.pi) ^ n : ℝ) : ℂ)) := by
                  ring
              _ = _ := by rw [hεε, one_mul]
          rw [Finset.sum_congr rfl fun i _ => hU i, Finset.sum_congr rfl fun j _ => hG j,
            Finset.sum_const, Finset.sum_const, Finset.card_univ, Finset.card_univ,
            Fintype.card_fin, Fintype.card_fin, hcountU γ hr he c M, hcountG δ hrδ heδ c M',
            nsmul_eq_mul, nsmul_eq_mul]
          rw [← hN_def]
          push_cast
          field_simp
        · have heδ : ¬ IsElliptic (σ.twistedNorm δ) := fun h => he ((hconj _ _ hδγ).2.mp h)
          unfold UnitaryStableClass.stableOrbitalIntegral TwistedStableClass.stableOrbitalIntegral
          rw [Finset.sum_eq_zero fun i _ => ?_, Finset.sum_eq_zero fun j _ => ?_]
          · have hc := hconj _ _ (M'.stablyConjugate j)
            rw [twistedOrbitalIntegral_const_mul,
              hL2 _ (hc.1.mp hrδ) (fun h => heδ (hc.2.mpr h)) c (M'.orbit j), mul_zero]
          · have hc := hconj _ _ (M.stablyConjugate i)
            rw [Langlands.TraceFormula.orbitalIntegral_const_mul,
              hE2 _ (hc.1.mp hr) (fun h => he (hc.2.mpr h)) c (M.orbit i), mul_zero]
    · intro δ hr hnot c O
      by_cases he : IsElliptic (σ.twistedNorm δ)
      · obtain ⟨t, ht⟩ := hellU _ hr he
        exact absurd ht (hnot t)
      · rw [twistedOrbitalIntegral_const_mul, hL2 δ hr he c O, mul_zero]
  · intro δ hr he c O M
    unfold TwistedStableClass.stableOrbitalIntegral
    rw [Finset.sum_congr rfl fun j _ =>
      ((hEll δ hr).2 he (M.representatives j) (M.stablyConjugate j) c O (M.orbit j)).symm,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, hcountG δ hr he c M, nsmul_eq_mul]
    push_cast
    field_simp

end Langlands.RealReductive.UnitaryEulerPoincare
