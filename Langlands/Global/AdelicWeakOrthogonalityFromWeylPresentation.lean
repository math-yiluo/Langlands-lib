import Langlands.Global.AdelicRelativeRegularizedPacketLimit
import Langlands.Global.AdelicRelativeWeylRayOrthogonality
import Langlands.Global.AdelicWeakPairingRelativeSlices
import Langlands.Global.AdelicWeakOrthogonalityRankZero
import Langlands.Global.AdelicWeakOrthogonalityCompactReduction

/-! # Reduction of weak constant term orthogonality to the normalized Weyl presentation -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory Set
open scoped CategoryTheory.MonObj ContDiff

set_option autoImplicit false

namespace Langlands.Global

open GroupScheme GroupScheme.RealTorusSpace AdelicGroupPoints Automorphic.GroupSchemeFunctions
  AdelicSiegelFactors ImaginaryAxis Langlands.Analysis.Meromorphic

attribute [local instance] StandardParabolicFamily.isClosedImmersion_p

/-- The finite Weyl presentation at the identity central translate, starting from a regularized
pairing with generic weak term expansions and a holomorphic continuation on the imaginary axis. -/
def RegularizedWeakPairingWeylPresentationStatement : Prop :=
  WeakConstantTermComponentPairingIntegrableStatement →
  ∀ (F : Type) [Field F] [NumberField F] (G : GroupScheme (Spec (CommRingCat.of F)))
    [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
    (fam : StandardParabolicFamily F G) (K : Subgroup (AdelicGroupPoints F G))
    (hK : IsIwasawaCompact (fam.p fam.bot) K),
  IsMaximalCompactSubgroup F G K →
  (∀ Q, IsMaximalCompactSubgroup F (fam.M Q)
    (K.comap (map F (fam.M Q) G (fam.l Q ≫ fam.p Q)).toMonoidHom)) →
  IsPositiveTorusCompatible F G fam.T fam.i fam.ν fam.T (𝟙 fam.T) K →
  ∀ {N d : ℕ} (rho : MatrixRepresentation G (Fin N)), 0 < N → IsClosedSubgroup rho →
  ∀ (hsmooth : SmoothOfRelativeDimension d G.X.hom) (hcalc : AdelicDifferentialCommutator F G hsmooth)
    (P : StandardIndex F G fam.i fam.ν) (Φ φ ψ : AdelicGroupPoints F G → ℂ),
  P ≠ fam.top → IsLogSquareIntegrableAutomorphicForm F G K rho hsmooth hcalc Φ →
  IsSquareIntegrableInducedForm K hK.isCompact rho hsmooth hcalc (fam.p P) (fam.iU P) (fam.l P) φ →
  fam.IsWeakConstantTerm hsmooth (K.comap (ofInfinite F G).toMonoidHom) rho P Φ ψ →
  ∀ (r : ParabolicRootPresentation (fam.p P) (fam.l P) (fam.a P))
    (_ : Mono r.data.i.hom.hom.left) (_ : Fintype (relativeWeylGroup r.data.i))
    (_ : Mono (CommGroupScheme.groupHom r.data.f).hom.hom.left)
    (hA : IsSplitTorus (fam.A P).toGrp) (hT : IsSplitTorus r.data.T.toGrp)
    (E : ComplexCharacterParameter F (fam.P P) → AdelicGroupPoints F G → ℂ)
    (D : Set (ComplexCharacterParameter F (fam.P P))),
    range (imaginaryParameter F (fam.P P)) ⊆ D →
    (∀ g, IsMeromorphicInCoordinatesOn (fun lam => E lam g) D) →
    (∃ R : ℝ, ∀ lam, r.IsRegularParameter hA hT R lam →
      E lam = (fam.isIwasawaCompact_index hK P).eisensteinSeries φ lam) →
  ∀ {n : ℕ} (full : (Fin n → ℝ) ≃ₗ[ℝ] RealCharacterParameter F (fam.P P))
    (vol : StandardIndex F G fam.i fam.ν → ℝ)
    (R : ℝ) (L : ∀ Q, fam.AffineExponentLabels P Q)
    (expansion : (Fin n → ℝ) → ∀ Q, fam.UnitaryPairingExpansion Q)
    (representative : V fam.T → (Fin n → ℂ) → ℂ)
    (domain : V fam.T → Set (Fin n → ℂ)),
    let generic := {x | realChart full (imaginarySlice x) ∈ fam.genericParameterRegion P L}
    Dense generic →
    (∀ x ∈ generic, fam.IsWeakConstantTermPairingExpansion hsmooth hcalc rho hK 1
      (E (realChart full (imaginarySlice x))) Φ (expansion x) ∧
      ∀ Q, (expansion x Q).IsLabelledBy (L Q) (realChart full (imaginarySlice x))) →
    (∀ T, fam.IsRegularTruncationParameter R T →
      IsOpen (domain T) ∧ range imaginarySlice ⊆ domain T ∧
      DifferentiableOn ℂ (representative T) (domain T) ∧
      ∀ x ∈ generic, representative T (imaginarySlice x) = fam.regularizedPairing vol (expansion x) T) →
    ∀ (v : V fam.T), v ≠ 0 → v ∈ fam.coroots.realCorootSpan →
      (∀ α ∈ simpleRelativeRoots fam.i fam.ν, 0 < eval fam.T α v) →
      fam.HasNormalizedWeylRayPairing P hK.isCompact φ ψ full v (vol P)
        (fun k : ℕ => representative ((k : ℝ) • v))

/-- The analytic inputs and the finite Weyl presentation imply the exact weak
constant term orthogonality statement for every admissible compact. -/
def WavePacketWeakConstantTermWeylReductionStatement : Prop :=
  EisensteinMeromorphicContinuationStatement.{0} → EisensteinImaginaryContinuationStatement →
  WavePacketRapidDecayStatement → WeakConstantTermComponentPairingIntegrableStatement →
  EisensteinTemperedTruncationEstimateStatement → RegularizedWeakPairingWeylPresentationStatement →
  WavePacketWeakConstantTermOrthogonalityStatement

set_option maxHeartbeats 1500000 in
set_option synthInstance.maxHeartbeats 400000 in
theorem wavePacketWeakConstantTermOrthogonality_of_weylPresentation :
    WavePacketWeakConstantTermWeylReductionStatement := by
  intro hMero hCont hDecay hConv hEstimate hWeyl
  refine wavePacketWeakConstantTerm_of_referenceCompact ?_ hCont
  intro F _ _ G _ _ _ fam
  obtain ⟨K, hK, C, T₀, vol, hmax, hLevi, hTorus, hC, hCov, hTotal, hVol, hEstimateK⟩ :=
    hEstimate F G fam
  refine ⟨K, hK, hmax, ?_⟩
  intro N d rho hsmooth hcalc hrho Φ hΦ horth P ψ hψ
  by_cases hP : P = fam.top
  · subst P
    exact wavePacketWeakConstantTermTopSingleFormOrthogonalityReduction hConv F G
      fam.connectedReductive K rho hsmooth hcalc hmax hrho fam hK Φ hΦ horth ψ hψ
  have hN : 0 < N := by
    rcases Nat.eq_zero_or_pos N with h | h
    · subst N
      exact (hP (fam.standardIndex_eq_top_of_rank_zero rho hrho P)).elim
    · exact h
  obtain ⟨ν, hν⟩ := hΦ.2.1
  obtain ⟨v, hv, hSpan, hPos⟩ := fam.exists_nonzero_characteristicDirection P hP
  refine fam.weakConstantTermRelativeSliceReduction P rho hsmooth hcalc K hK.isCompact Φ ψ ν hν hψ ?_
  intro φ hφ
  let hKP := fam.isIwasawaCompact_index hK P
  let r : ParabolicRootPresentation (fam.p P) (fam.l P) (fam.a P) :=
    ⟨⟨fam.T, fam.i, fam.ν, P.val, fam.f P⟩, fam.isCompatible P⟩
  let hi : Mono r.data.i.hom.hom.left := r.isCompatible.maximalSplit.isSplitSubtorus.mono
  let hW : Fintype (relativeWeylGroup r.data.i) :=
    @Fintype.ofFinite _ (fam.connectedReductive.finite_relativeWeylGroup r.data.i
      r.isCompatible.maximalSplit)
  let hF : Mono (CommGroupScheme.groupHom r.data.f).hom.hom.left := by
    have := r.isCompatible.splitComponent.isCentralSplitTorus.1.mono
    have := r.isCompatible.levi.isClosedSubgroup.mono
    have := r.isCompatible.parabolic.isClosedSubgroup.mono
    have : Mono (fam.a P ≫ fam.l P ≫ fam.p P).hom.hom.left := by
      change Mono ((fam.a P).hom.hom.left ≫ (fam.l P).hom.hom.left ≫ (fam.p P).hom.hom.left)
      infer_instance
    exact mono_of_mono_fac (congrArg (fun z => z.hom.hom.left) r.isCompatible.factor_comp)
  let hA : IsSplitTorus (fam.A P).toGrp := r.isCompatible.splitComponent.1.1.1
  let hT : IsSplitTorus r.data.T.toGrp := r.isCompatible.maximalSplit.isSplitSubtorus.1
  obtain ⟨family, D, hFamily⟩ := hCont F G (fam.P P) (fam.M P) (fam.U P) (fam.A P)
    (fam.p P) (fam.iU P) (fam.l P) (fam.a P) r hA hT fam.connectedReductive
    (fam.isUnipotentRadical P) K hKP rho hsmooth hcalc hmax hrho 1 (fun _ => φ) (fun _ => hφ)
  let E := family (0 : Fin 1)
  have hD := hFamily.1
  have hE := hFamily.2.1 (0 : Fin 1)
  have hReg := hFamily.2.2 (0 : Fin 1)
  let : FiniteDimensional ℂ (ComplexCharacterParameter F (fam.P P)) :=
    finiteDimensional_complexCharacterParameter r fam.connectedReductive
  let : FiniteDimensional ℝ (RealCharacterParameter F (fam.P P)) :=
    ImaginaryAxis.finiteDimensional_real (X := rationalCharacters (fam.P P))
  let n := Module.finrank ℝ (RealCharacterParameter F (fam.P P))
  let full : (Fin n → ℝ) ≃ₗ[ℝ] RealCharacterParameter F (fam.P P) :=
    (Module.finBasis ℝ (RealCharacterParameter F (fam.P P))).equivFun.symm
  let : FiniteDimensional ℝ (V fam.T) := hT.finite_realCocharacterSpace
  let eT := (Module.finBasis ℝ (V fam.T)).equivFun
  obtain ⟨hZ, _, _⟩ := fam.standardPositiveLog fam.top
  let eZ := (Module.finBasis ℝ (RealCharacterDual F (fam.P fam.top))).equivFun
  obtain ⟨R, L, expansion, representative, domain, _, _, hDense, hExp, hRep, hEst⟩ :=
    hEstimateK rho hsmooth hcalc hrho P Φ φ hΦ hφ (fam.isClosedImmersion_p P) hKP
      r hi hW hF hA hT E D hD hE hReg full (realChart full) eT eZ (realChart_I_mul full)
  have hIx (x : Fin n → ℝ) : (fun j => (x j : ℂ) * Complex.I) = imaginarySlice x :=
    funext fun j => mul_comm _ _
  have hSlice : (fun x : Fin n → ℝ => fun j => (x j : ℂ) * Complex.I) = imaginarySlice :=
    funext hIx
  simp only [hIx] at hDense
  simp only [hIx, hSlice] at hExp hRep hEst
  have hEc (x : Fin n → ℝ) :
      realChart full (imaginarySlice x) = imaginaryParameter F (fam.P P) (full x) := by
    rw [← hIx x, realChart_I_mul]
  have hPresentation := hWeyl hConv F G fam K hK hmax hLevi hTorus rho hN hrho hsmooth hcalc
    P Φ φ ψ hP hΦ hφ hψ r hi hW hF hA hT E D hD hE hReg full vol R L
    (fun x => expansion x 1) (fun T => representative T 1) (fun T => domain T 1)
    hDense (fun x hx => hExp x hx 1) (fun T hTreg => hRep T hTreg 1) v hv hSpan hPos
  refine fam.relativeWeylRayOrthogonality P hK.isCompact φ ψ full v (vol P)
    (fun k : ℕ => representative ((k : ℝ) • v) 1) (hVol P) hPos hPresentation ?_
  intro relative f hf hfs
  exact (fam.relativeRegularizedPacketLimit hK C T₀ P hKP r hA hT full eT eZ relative
    hMero hDecay hC hCov hTotal hmax rho hN hrho hsmooth hcalc Φ φ hΦ horth hφ E D
    hD hE hReg R (fun T => representative T 1) (fun T => domain T 1)
    (fun T hTreg => by
      obtain ⟨ho, ha, hd, _⟩ := hRep T hTreg 1
      exact ⟨ho, ha, hd⟩)
    (fun δ hδ Λ hΛ => by
      obtain ⟨B, ε, k, hB, hε, hBound⟩ := hEst δ hδ Λ hΛ
      refine ⟨B, ε, k, hB, hε, fun T hTreg hMargin x hx => ?_⟩
      simpa only [hEc] using (hBound T hTreg hMargin 1 x hx).2)
    v hv hSpan hPos f hf hfs).2

end Langlands.Global
