import Langlands.Automorphic.GroupSchemeInvariantFormsComparison
import Langlands.Global.AdelicEisensteinConstantTermDecayReduction
import Langlands.Global.AdelicWavePacketChamberDecayReduction

/-! # Uniform temperedness of the derivatives of the continued Eisenstein series -/

noncomputable section

open AlgebraicGeometry CategoryTheory NumberField Set
open scoped CategoryTheory.MonObj NNReal

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Global

open GroupScheme Automorphic.GroupSchemeFunctions AdelicGroupPoints AdelicSiegelFactors
  InfiniteAdelicGroupPoints Langlands.Analysis.Meromorphic

/-- One smooth family represents the continued Eisenstein values at all imaginary parameters.
On each compact parameter set all archimedean derivative words satisfy the tempered Siegel
bound with a common logarithmic exponent. -/
def EisensteinDerivativeTemperednessStatement : Prop :=
  ∀ (F : Type) [Field F] [NumberField F]
    (G P M U : GroupScheme (Spec (CommRingCat.of F)))
    (A : CommGroupScheme (Spec (CommRingCat.of F)))
    [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
    [IsAffine P.X.left] [IsAffine M.X.left] [LocallyOfFiniteType M.X.hom]
    (p : P ⟶ G) [IsClosedImmersion p.hom.hom.left] (iU : U ⟶ P) (l : M ⟶ P)
    (a : A.toGrp ⟶ M) (r : ParabolicRootPresentation p l a)
    [Mono r.data.i.hom.hom.left] [Fintype (relativeWeylGroup r.data.i)]
    [Mono (CommGroupScheme.groupHom r.data.f).hom.hom.left]
    (hA : IsSplitTorus A.toGrp) (hT : IsSplitTorus r.data.T.toGrp),
    haveI : LocallyOfFiniteType P.X.hom :=
      IsClosedSubgroup.locallyOfFiniteType (j := p) ‹IsClosedImmersion p.hom.hom.left›
    IsConnectedReductive G → LeviSubgroup.IsGeometricUnipotentRadical iU →
    ∀ (K : Subgroup (AdelicGroupPoints F G)) (hK : IsIwasawaCompact p K) {N d : ℕ}
      (rho : MatrixRepresentation G (Fin N))
      (hsmooth : SmoothOfRelativeDimension d G.X.hom)
      (hcalc : AdelicDifferentialCommutator F G hsmooth) (φ : AdelicGroupPoints F G → ℂ),
      IsMaximalCompactSubgroup F G K → 0 < N → IsClosedSubgroup rho →
      IsSquareIntegrableInducedForm K hK.isCompact rho hsmooth hcalc p iU l φ →
      ∀ (E : ComplexCharacterParameter F P → AdelicGroupPoints F G → ℂ)
        (D : Set (ComplexCharacterParameter F P)),
        Set.range (imaginaryParameter F P) ⊆ D →
        (∀ g, IsMeromorphicInCoordinatesOn (fun lam => E lam g) D) →
        (∃ R : ℝ, ∀ lam, r.IsRegularParameter hA hT R lam → E lam = hK.eisensteinSeries φ lam) →
        ∀ {n : ℕ} (e : (Fin n → ℝ) ≃ₗ[ℝ] RealCharacterParameter F P),
          ∃ f : (Fin n → ℝ) → FinitePlotSmoothRationalFunctions F G,
            (∀ x, evaluate F G (f x).val = E (imaginaryParameter F P (e x))) ∧
            (∀ y, Continuous (fun x => evaluate F G (f x).val y)) ∧
            ∀ (C : Set (Fin n → ℝ)), IsCompact C →
              ∃ k : ℕ, ∀ (w : List (smoothModel F d))
                (T : CommGroupScheme (Spec (CommRingCat.of F))) (i : T.toGrp ⟶ G)
                (ν : cocharacterLattice T) (T₀ : CommGroupScheme (Spec (CommRingCat.of F)))
                (j : T₀ ⟶ T), IsSiegelAlgebraicSetup F G T i ν T₀ j →
                ∀ (t : ℝ≥0ˣ) (Ω : Set (AdelicGroupPoints F G)), IsCompact Ω →
                  ∃ B : ℝ, 0 ≤ B ∧ ∀ x ∈ C, ∀ z ∈ RestrictionSplitCentre.canonicalSubgroup F G,
                    ∀ b ∈ PositiveRealTorus.weakSimpleRootChamber F T₀ T j G i ν t, ∀ ω ∈ Ω,
                      let y := z * positiveMap F G T i T₀ j b * ω
                      ‖adelicIteratedDirectionalValue hsmooth w (evaluate F G (f x).val) y‖ ≤
                        B * Real.sqrt (siegelModulus F G T i ν T₀ j b) * adelicLogHeight F G rho y ^ k

set_option maxHeartbeats 2800000 in
/-- Apply the Siegel bound to the derivative family with its unchanged subunitary shift
polynomials. The exponent depends only on their uniform degree bound. -/
theorem eisensteinDerivativeTemperedness
    (hgrowth : EisensteinUnitaryUniformGrowthStatement) (hexp : EisensteinUnitaryExponentStatement) :
    EisensteinDerivativeTemperednessStatement := by
  classical
  intro F _ _ G P M U A _ _ _ _ _ _ p _ iU l a r _ _ _ hA hT hG hU K hK N d rho hsmooth hcalc
    φ hKmax hN hrho hφ E D hD hE hreg n e
  have hg := hgrowth F G P M U A p iU l a r hA hT hG hU K hK rho hsmooth hcalc φ hKmax hrho hφ
    E D hD hE hreg n e
  have hExists (x : Fin n → ℝ) : ∃ v : FinitePlotSmoothRationalFunctions F G,
      evaluate F G v.val = E (imaginaryParameter F P (e x)) := by
    obtain ⟨_, _, f, _, hf, _⟩ := hg {x} isCompact_singleton
    exact ⟨f x, hf x (mem_singleton x)⟩
  choose f hf using hExists
  refine ⟨f, hf, fun y => ?_, fun C hC => ?_⟩
  · simp only [hf]
    exact ChamberDecay.continuous_imaginary_of_isMeromorphic (hE y) hD e
  obtain ⟨L, R, g, hL, hgE, hgrowth⟩ := hg C hC
  have hfg (x : Fin n → ℝ) (hx : x ∈ C) : f x = g x :=
    finitePlotSmoothEvaluation_injective F G ((hf x).trans (hgE x hx).symm)
  obtain ⟨m, hm⟩ := hexp F G P M U A p iU l a r hA hT hG hU K hK rho hsmooth hcalc φ
    hKmax hrho hφ E D hD hE hreg n e C hC
  refine ⟨2 * m, fun w T i ν T₀ j hsetup t Ω hΩ => ?_⟩
  obtain ⟨hi, hν, -, -, -, -, -, -, Z₀, zc, hzc, -⟩ := id hsetup
  let fam := StandardParabolicFamily.ofMaximalSplitTorus hG i hi ν hν
  let : Fintype (simpleRelativeRoots fam.i fam.ν) :=
    (hi.isSplitSubtorus.1.finite_simpleRelativeRoots i ν).fintype
  obtain ⟨Fr⟩ := StandardParabolicFamily.TorusFrame.nonempty (𝓕 := fam)
  let W : Set (List (smoothModel F d)) := {w}
  have hW : W.Finite := finite_singleton w
  have hgW := ConstantTermDecay.isUniformGrowthFamily_wordFamily rho hsmooth hcalc hN hgrowth hW
  obtain ⟨_, _, hCTsm, hComm⟩ := ConstantTermDecay.family_regularity rho hsmooth hcalc
    (𝓕 := fam) g C L R hL hgrowth
  have hExp J (x : (Fin n → ℝ) × List (smoothModel F d)) (hx : x ∈ C ×ˢ W) :
      fam.HasSubunitaryShiftEquations J m
        (fam.constantTerm J (evaluate F G (ConstantTermDecay.wordFamily hsmooth hcalc g x).val)) := by
    rw [ConstantTermDecay.evaluate_wordFamily, hComm J x.1 hx.1]
    apply ConstantTermDecay.hasSubunitaryShiftEquations_adelicIteratedDirectionalValue hsmooth
      _ (hCTsm J x.1 hx.1)
    rw [hgE x.1 hx.1]
    exact hm fam J x.1 hx.1
  obtain ⟨B, hB⟩ := StandardParabolicFamily.siegel_bound_of_family halfModulusRootProduct Fr rho
    hsmooth hcalc hN hrho _ (C ×ˢ W) L R m hL hgW hExp j zc hzc t Ω hΩ
  refine ⟨max B 0, le_max_right _ _, fun x hx z hz b hb ω hω => ?_⟩
  have hh := hB (x, w) ⟨hx, mem_singleton w⟩ z hz b hb ω hω
  rw [ConstantTermDecay.evaluate_wordFamily] at hh
  rw [hfg x hx]
  exact hh.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.sqrt_nonneg _))
    (pow_nonneg (zero_le_one.trans (one_le_adelicLogHeight rho _)) _))

end Langlands.Global
