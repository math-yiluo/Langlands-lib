import Langlands.Global.AdelicTopSourceWeakPairingExpansion
import Langlands.Global.AdelicTopParameterTwistWeakConstantTerm
import Langlands.Global.AdelicCharacteristicSectorExhaustion
import Langlands.Global.AdelicTruncationAnalyticAssembly

/-! # The positive-rank full-source estimate from characteristic increments -/

noncomputable section

open AlgebraicGeometry CategoryTheory MeasureTheory Filter Set Metric
open scoped CategoryTheory.MonObj Topology ContDiff

set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4000

namespace Langlands.Global.StandardParabolicFamily

open GroupScheme GroupScheme.RealTorusSpace AdelicGroupPoints AdelicSiegelFactors
  Automorphic.GroupSchemeFunctions ImaginaryAxis

variable {F : Type} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom] [IsAffine G.X.left]
  [LocallyOfFiniteType G.X.hom] (fam : StandardParabolicFamily F G)
  {K : Subgroup (AdelicGroupPoints F G)} (hK : IsIwasawaCompact (fam.p fam.bot) K)
  (C : CompactFactors F G (Standard.unipotentScheme fam.i fam.ν ∅)
    (Standard.leviScheme fam.i fam.ν ∅)) (T₀ : V fam.T)

local notation "A" => AdelicGroupPoints F G
local notation "QG" => NormOneRationalQuotient F G
local notation "dg" => normOneRationalQuotientHaarMeasure F G
local notation "P" => fam.P fam.top
local notation "pG" => fam.p fam.top
local notation "Idx" => StandardIndex F G fam.i fam.ν
local notation "Kinf" => K.comap (ofInfinite F G).toMonoidHom
local notation "Z" => fam.positiveSplitComponent fam.top

local instance : IsClosedImmersion (pG).hom.hom.left := fam.isClosedImmersion_p fam.top

/-- For a full source in positive rank the comparison follows from integrability, proper
weak vanishing, and comparable characteristic increments of the untwisted pairing.
The Haar normalization at the full parabolic is chosen before the forms. -/
def TopSourceTruncationEstimateStatement : Prop :=
    (simpleRelativeRoots fam.i fam.ν).Nonempty → IsMaximalCompactSubgroup F G K →
    C.compactSubgroup = K → ArthurTruncation.IsRationalCovering C →
    (∀ q : QG, ∃ T, q ∈ fam.truncationRegion hK C T₀ T) →
  ∃ c : ℝ, 0 < c ∧ ∀ (vol : Idx → ℝ), vol fam.top = c⁻¹ →
  ∀ {N d : ℕ} (rho : MatrixRepresentation G (Fin N))
    (hsmooth : SmoothOfRelativeDimension d G.X.hom) (hcalc : AdelicDifferentialCommutator F G hsmooth),
    IsClosedSubgroup rho →
  ∀ (φ Φ : A → ℂ), IsLogSquareIntegrableAutomorphicForm F G K rho hsmooth hcalc Φ →
    IsSquareIntegrableInducedForm K hK.isCompact rho hsmooth hcalc pG (fam.iU fam.top) (fam.l fam.top) φ →
    Integrable (fam.truncatedPairingIntegrand 1 φ Φ) dg →
    (∀ Q : Idx, Q ≠ fam.top → fam.IsWeakConstantTerm hsmooth Kinf rho Q φ 0) →
    (∀ Q : Idx, Q ≠ fam.top → ∃ v, fam.IsWeakConstantTerm hsmooth Kinf rho Q Φ v) →
  ∀ (hKP : IsIwasawaCompact pG K) (r : ParabolicRootPresentation pG (fam.l fam.top) (fam.a fam.top))
    (_ : Mono r.data.i.hom.hom.left) (_ : Fintype (relativeWeylGroup r.data.i))
    (_ : Mono (CommGroupScheme.groupHom r.data.f).hom.hom.left)
    (hA : IsSplitTorus (fam.A fam.top).toGrp) (hT : IsSplitTorus r.data.T.toGrp)
    (E : ComplexCharacterParameter F P → A → ℂ),
    (∃ R : ℝ, ∀ lam, r.IsRegularParameter hA hT R lam → E lam = hKP.eisensteinSeries φ lam) →
  ∀ {n nT nZ : ℕ} (e : (Fin n → ℝ) ≃ₗ[ℝ] RealCharacterParameter F P)
    (ec : (Fin n → ℂ) ≃ₗ[ℂ] ComplexCharacterParameter F P)
    (eT : V fam.T ≃ₗ[ℝ] (Fin nT → ℝ))
    (eZ : RealCharacterDual F P ≃ₗ[ℝ] (Fin nZ → ℝ)),
    (∀ x, ec (imaginarySlice x) = imaginaryParameter F P (e x)) →
    (∃ R₀ > (0 : ℝ), ∀ δ > (0 : ℝ), ∃ B ε : ℝ, 0 ≤ B ∧ 0 < ε ∧
      ∀ t ∈ fam.truncationSector eT δ, ∀ s ∈ fam.truncationSector eT δ,
        fam.IsRegularTruncationParameter R₀ (eT.symm t) → ‖s‖ ≤ ‖t‖ →
        dist (fam.truncatedPairing hK C T₀ (eT.symm t) 1 φ Φ)
          (fam.truncatedPairing hK C T₀ (eT.symm (t + s)) 1 φ Φ) ≤ B * Real.exp (-ε * ‖t‖)) →
    ∃ (R : ℝ) (L : ∀ Q : Idx, fam.AffineExponentLabels fam.top Q)
      (expansion : (Fin n → ℝ) → Z → ∀ Q : Idx, fam.UnitaryPairingExpansion Q)
      (omega : V fam.T → Z → (Fin n → ℂ) → ℂ) (DOmega : V fam.T → Z → Set (Fin n → ℂ)),
      let U := {x | ec (imaginarySlice x) ∈ fam.genericParameterRegion fam.top L}
      0 < R ∧ U = Set.univ ∧ IsOpen U ∧ Dense U ∧
      (∀ x ∈ U, ∀ z,
        fam.IsWeakConstantTermPairingExpansion hsmooth hcalc rho hK z
          (E (ec (imaginarySlice x))) Φ (expansion x z) ∧
        ∀ Q, (expansion x z Q).IsLabelledBy (L Q) (ec (imaginarySlice x))) ∧
      (∀ T, fam.IsRegularTruncationParameter R T → ∀ z,
        IsOpen (DOmega T z) ∧ Set.range (imaginarySlice (n := n)) ⊆ DOmega T z ∧
        DifferentiableOn ℂ (omega T z) (DOmega T z) ∧
        ∀ x ∈ U, omega T z (imaginarySlice x) = fam.regularizedPairing vol (expansion x z) T) ∧
      ∀ δ : ℝ, 0 < δ → ∀ Λ : Set (Fin n → ℝ), Bornology.IsBounded Λ →
        ∃ (B ε : ℝ) (k : ℕ), 0 < B ∧ 0 < ε ∧
        ∀ T, fam.IsRegularTruncationParameter R T →
        (∀ α ∈ simpleRelativeRoots fam.i fam.ν, δ * ‖eT T‖ ≤ eval fam.T α T) →
        ∀ z, ∀ x ∈ Λ,
          IntegrableOn (fam.truncatedPairingIntegrand z (E (ec (imaginarySlice x))) Φ)
            (fam.truncationRegion hK C T₀ T) dg ∧
          ‖fam.truncatedPairing hK C T₀ T z (E (ec (imaginarySlice x))) Φ - omega T z (imaginarySlice x)‖ ≤
            B * Real.exp (-ε * ‖eT T‖) * (1 + ‖eZ (characterLog F P z.val)‖ ^ k)

set_option maxHeartbeats 5300000 in
theorem topSourceTruncationEstimate : fam.TopSourceTruncationEstimateStatement hK C T₀ := by
  classical
  intro hroot hMax hC hcov hcover
  obtain ⟨c, hCpos, hExp⟩ := fam.topSourceWeakPairingExpansion hK
  refine ⟨c, hCpos, ?_⟩
  intro vol hVol N d rho hsmooth hcalc hrho φ Φ hΦ hφ hInt hWeak hTest hKP r _ _ _ hA hT E hE
    n nT nZ e ec eT eZ hCoord hInc
  obtain ⟨R₀, hR₀, hInc⟩ := hInc
  obtain ⟨hTw, hTop⟩ := fam.topEisensteinContinuation hKP hMax hrho hφ r hA hT E hE
  have hTw' (lam : ComplexCharacterParameter F P) :
      E lam = (fam.isIwasawaCompact_index hK fam.top).parameterTwist φ lam := hTw lam
  let Im (x : Fin n → ℝ) := ec (imaginarySlice x)
  let I := ∫ q : QG, fam.truncatedPairingIntegrand 1 φ Φ q ∂dg
  let f (_ : V fam.T) (_ : Fin n → ℂ) := I
  let L (Q : Idx) : fam.AffineExponentLabels fam.top Q :=
    ⟨if Q = fam.top then 1 else 0, fun _ => 0, fun _ => 0⟩
  have hEmpty : IsEmpty (fam.relativeSimpleRoots fam.top : Type) :=
    ⟨fun a => (Finset.mem_filter.mp a.property).2
      ((ArthurTruncation.mem_simpleFinset _ _).mp (Finset.mem_filter.mp a.property).1)⟩
  have hNone (Q : Idx) (k : Fin (L Q).size) (a : fam.relativeSimpleRoots Q) : False := by
    by_cases hQ : Q = fam.top
    · subst Q
      exact hEmpty.false a
    · have hz : (L Q).size = 0 := ite_eq_right hQ
      exact Fin.elim0 (Fin.cast hz k)
  let U := {x : Fin n → ℝ | Im x ∈ fam.genericParameterRegion fam.top L}
  have hU : U = Set.univ := Set.eq_univ_of_forall fun x Q k a => (hNone Q k a).elim
  have hEw (x : Fin n → ℝ) : ∃ data : ∀ Q : Idx, fam.UnitaryPairingExpansion Q,
      fam.IsWeakConstantTermPairingExpansion hsmooth hcalc rho hK 1 (E (Im x)) Φ data ∧
      (∀ Q, (data Q).IsLabelledBy (L Q) (Im x)) ∧
      ∀ T, fam.regularizedPairing vol data T = I := by
    have hTop' : fam.IsWeakConstantTerm hsmooth Kinf rho fam.top (E (Im x)) (E (Im x)) := by
      simpa only [Im, hCoord] using hTop (e x)
    have hProper (Q : Idx) (hQ : Q ≠ fam.top) :
        fam.IsWeakConstantTerm hsmooth Kinf rho Q (E (Im x)) 0 := by
      rw [hTw' _]
      have him : parameterRealPart F P (Im x) = 0 := by
        change parameterRealPart F P (ec (imaginarySlice x)) = 0
        rw [hCoord, parameterRealPart_imaginaryParameter]
      have hv := fam.topParameterTwistWeakConstantTerm Q (fam.isIwasawaCompact_index hK fam.top)
        rho hsmooth hMax hrho (Im x) him (hWeak Q hQ)
      simpa only [show (fam.isIwasawaCompact_index hK fam.top).parameterTwist 0 (Im x) = 0 from
        funext (fun g => zero_mul _)] using hv
    rw [hTw' _] at hTop' hProper ⊢
    obtain ⟨data, hd, ht, hp, hReg⟩ := hExp rho hsmooth hcalc φ Φ hφ hΦ hInt (Im x) hTop' hProper hTest
    refine ⟨data, hd, ?_, hReg vol hVol⟩
    intro Q lam hlam
    by_cases hQ : Q = fam.top
    · subst Q
      rw [ht] at hlam
      refine ⟨⟨0, by change 0 < (if fam.top = fam.top then 1 else 0); simp⟩, ?_⟩
      simpa only [L, AffineExponentLabels.label, LinearMap.zero_apply, zero_add] using
        (Finset.mem_singleton.mp hlam).symm
    · rw [hp Q hQ] at hlam
      exact (Finset.notMem_empty lam hlam).elim
  choose data hData hLabel hReg using hEw
  have hIntegrand (x : Fin n → ℝ) :
      fam.truncatedPairingIntegrand 1 (E (ec (imaginarySlice x))) Φ = fam.truncatedPairingIntegrand 1 φ Φ :=
    (hTw' _).symm ▸ fam.topParameterTwist_truncatedPairingIntegrand_one hK (Im x) φ Φ
  have hPairing (T : V fam.T) (x : Fin n → ℝ) :
      fam.truncatedPairing hK C T₀ T 1 (E (ec (imaginarySlice x))) Φ =
        fam.truncatedPairing hK C T₀ T 1 φ Φ := by
    simp only [truncatedPairing, hIntegrand]
  obtain ⟨ν, hν⟩ := hΦ.2.1
  let a (z : Z) (s : Fin n → ℂ) := fam.truncationCentralFactor fam.top z (ec s)
  let b (z : Z) := parameterPower F G (imaginaryParameter F G ν) (fam.centralPoint z)
  have hCentral (z : Z) : Differentiable ℂ (a z) ∧ ∀ x,
      fam.centralTranslate z (E (Im x)) = a z (imaginarySlice x) • E (Im x) ∧
      fam.centralTranslate z Φ = b z • Φ ∧ ‖a z (imaginarySlice x) * starRingEnd ℂ (b z)‖ = 1 := by
    refine ⟨fam.differentiable_truncationCentralFactor fam.top z ec, fun x => ?_⟩
    refine ⟨?_, fam.centralTranslate_of_unitary_centralCharacter ν hν z, ?_⟩
    · rw [hTw' _]
      exact fam.centralTranslate_parameterTwist fam.top (fam.isIwasawaCompact_index hK fam.top) hφ.2.1 (Im x) z
    · have hb : ‖b z‖ = 1 := by
        simp [b, parameterPower, Complex.norm_exp, complexParameterPairing_re, parameterRealPart_imaginaryParameter]
      rw [norm_mul, Complex.norm_conj, hb, mul_one]
      change ‖fam.truncationCentralFactor fam.top z (ec (imaginarySlice x))‖ = 1
      rw [hCoord]
      exact fam.norm_truncationCentralFactor_imaginary fam.top z (e x)
  have hf (T : V fam.T) : HasImaginaryHyperplanePresentation (f T) Set.univ := by
    intro x hx
    refine ⟨0, Fin.elim0, Set.univ, f T, fun j => Fin.elim0 j, fun j => Fin.elim0 j,
      isOpen_univ, mem_univ _, differentiableOn_const I, ?_⟩
    intro y hy
    simp only [Finset.prod_of_isEmpty, one_mul]
  have hContinuity (T : V fam.T) :
      Continuous (fun x : Fin n → ℝ => fam.truncatedPairing hK C T₀ T 1 (E (ec (imaginarySlice x))) Φ) ∧
      ∀ x : Fin n → ℝ, IntegrableOn (fam.truncatedPairingIntegrand 1 (E (ec (imaginarySlice x))) Φ)
        (fam.truncationRegion hK C T₀ T) dg := by
    refine ⟨?_, fun x => ?_⟩
    · simp only [hPairing]
      exact continuous_const
    · rw [hIntegrand]
      exact hInt.integrableOn
  obtain ⟨R, expansion, omega, DOmega, _, hR, ho, hd, he, hOmega, hb⟩ :=
    fam.truncationAnalyticAssembly hroot hK C T₀ vol fam.top rho hsmooth hcalc ec eT eZ E Φ R₀ L data
      Set.univ f a b hR₀ (fun Q k α => (hNone Q k α).elim) isOpen_univ dense_univ
      (by change _ = U; rw [hU, preimage_univ]) hCentral
      (fun x _ => ⟨hData x, hLabel x⟩)
      (fun T _ => hContinuity T)
      (fun T _ => ⟨differentiableOn_const I, hf T, fun x _ => (hReg x T).symm⟩)
      (by
        intro δ hδ Λ hΛ hBdd
        obtain ⟨B, ε, hB, hε, hBound⟩ := hInc δ hδ
        refine ⟨B, ε, hB, hε, fun x hx t ht s hs hT hst => ?_⟩
        simp only [hPairing, f, dist_sub_right]
        exact hBound t ht s hs hT hst)
      (by
        intro δ hδ β hβ hβc hβs
        let l := comap (fun t : Fin nT → ℝ => ‖t‖) atTop ⊓ 𝓟 (fam.truncationSector eT δ)
        let A₀ (t : Fin nT → ℝ) := fam.truncatedPairing hK C T₀ (eT.symm t) 1 φ Φ
        have h : Tendsto A₀ l (𝓝 I) := fam.characteristicSectorIntegralLimit hK C T₀ hC hcov hcover eT δ hδ
          (fam.truncatedPairingIntegrand 1 φ Φ) hInt
        have h₀ : Tendsto (fun t => A₀ t - I) l (𝓝 (I - I)) := h.sub tendsto_const_nhds
        rw [sub_self] at h₀
        have hLim := h₀.const_mul (∫ x, (β x : ℂ))
        rw [mul_zero] at hLim
        refine hLim.congr' (Eventually.of_forall fun t => ?_)
        simp only [hPairing, f, Complex.real_smul]
        exact (integral_mul_const (A₀ t - I) (fun x => (β x : ℂ))).symm)
  exact ⟨R, L, expansion, omega, DOmega, hR, hU, ho, hd, he, hOmega, hb⟩

end Langlands.Global.StandardParabolicFamily
