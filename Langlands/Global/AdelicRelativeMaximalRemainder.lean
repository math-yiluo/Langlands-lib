import Langlands.Global.AdelicSiegelMaximalRemainder
import Langlands.Global.AdelicConstantTermAutomorphyProof
import Langlands.Global.AdelicCuspidalExponentRegionBound

/-! # One-root decay of a relative maximal constant-term remainder -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory NumberField Set
open scoped CategoryTheory.MonObj Manifold ContDiff NNReal

set_option autoImplicit false

namespace Langlands.Global

open GroupScheme AdelicGroupPoints InfiniteAdelicGroupPoints AdelicSiegelFactors PositiveRealTorus
  Automorphic.GroupSchemeFunctions RepresentationGrowth

/-- For an automorphic function on a standard parabolic quotient, Siegel chamber growth
of its first orbit derivatives gives a one-root decay gain for the difference from its
relative maximal ordinary constant term. -/
def RelativeMaximalRemainderDecayStatement : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (G : GroupScheme (Spec (CommRingCat.of F)))
    [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
    (fam : StandardParabolicFamily F G) (Kinf : Subgroup (InfiniteAdelicGroupPoints F G))
    {N d : ℕ} (rho : MatrixRepresentation G (Fin N))
    (hsmooth : SmoothOfRelativeDimension d G.X.hom), 0 < N → IsClosedSubgroup rho →
    ∀ (J : StandardIndex F G fam.i fam.ν) (f : AdelicGroupPoints F G → ℂ),
      fam.IsAutomorphicOn hsmooth Kinf rho J f →
    ∀ (T₀ : CommGroupScheme (Spec (CommRingCat.of F))) (j : T₀ ⟶ fam.T),
      IsSiegelAlgebraicSetup F G fam.T fam.i fam.ν T₀ j →
      (∀ X : smoothModel F d, fam.HasSiegelChamberGrowth j rho (adelicDirectionalValue hsmooth X f)) →
    ∀ α : J.val, fam.HasWeightedSiegelChamberGrowth j rho
      (fun a => Real.sqrt (siegelModulus F G fam.T fam.i fam.ν T₀ j a) * relativeCharacterDecay j α.val a)
      (f - fam.constantTerm (fam.removeSimpleRoot J α.val) f)

set_option maxHeartbeats 1400000 in
/-- Compare the relative constant term with the ambient maximal constant term. Its remainder
has zero ambient maximal constant term, and a first derivative of the remainder is bounded
using probability averaging of the first derivative of the original function. -/
theorem relativeMaximalRemainderDecay : RelativeMaximalRemainderDecayStatement := by
  intro F _ _ G _ _ _ fam Kinf N d rho hsmooth hN hrho J f hf T₀ j hsetup hGrowth α
  let A := AdelicGroupPoints F G
  let M := fam.omitSimpleRoot α.val
  let Q := fam.removeSimpleRoot J α.val
  let p := fam.iU M ≫ fam.p M
  let g := fam.constantTerm M f
  let D := adelicDirectionalValue hsmooth
  let aG := positiveMap F G fam.T fam.i T₀ j
  let δ := siegelModulus F G fam.T fam.i fam.ν T₀ j
  let σ (a : intrinsicSubgroup F T₀) := 1 + Real.log (adelicHeight F G rho (aG a))
  let := fun v : InfinitePlace F => InfinitePlaceGroupPoints.completionRCLike F v
  let := smoothChartedSpace F G hsmooth
  have hp : IsClosedSubgroup p :=
    (fam.isUnipotentRadical M).1.isClosedSubgroup.comp (fam.isCompatible M).parabolic.isClosedSubgroup
  let : IsClosedImmersion p.hom.hom.left := hp
  let : IsAffine (fam.U M).X.left := isAffine_left_of_isClosedSubgroup F p hp
  have hQJ : Q ≤ J := inter_subset_left
  have hQM : Q ≤ M := inter_subset_right
  have hfS : IsAdelicSmoothFunction F G f := hf.2.1
  have hfMin := fam.isLeftInvariantUnder_rationalImage_of_le
    (show fam.bot ≤ J from empty_subset _) hf.1
  have hfRad (u : AdelicGroupPoints F (fam.U J)) (x : A) :
      f (map F (fam.U J) G (fam.iU J ≫ fam.p J) u * x) = f x :=
    hf.1 _ (Subgroup.mem_sup_left ⟨u, rfl⟩) x
  have hCT : g = fam.constantTerm Q f :=
    fam.adelicRelativeCuspidalConstantTerm J α.val α.property f hfS.1 hfMin hfRad
  have hAuto : fam.IsAutomorphicOn hsmooth Kinf rho Q g := by
    rw [hCT]
    exact constantTermAutomorphy F G fam Kinf rho hsmooth hrho J Q hQJ f hf
  have hgS : IsAdelicSmoothFunction F G g := hAuto.2.1
  have hfR : IsLeftInvariantUnder F G (rationalImage F p) f :=
    fun u hu => hfMin u (fam.radical_rationalImage_le_minimalParabolic M hu)
  have hgU : ∀ u ∈ parabolicUnipotentImage F (fam.p M) (fam.iU M), ∀ x : A, g (u * x) = g x := by
    intro u hu x
    apply hAuto.1 _ _ x
    apply Subgroup.mem_sup_left
    exact fam.radical_le_of_le hQM _ hu
  have hgR : IsLeftInvariantUnder F G (rationalImage F p) g := by
    intro u hu x
    obtain ⟨v, hv⟩ := (mem_rationalImage_iff p u).mp hu
    exact hgU u ⟨rational F (fam.U M) v, hv⟩ x
  have hRad {φ : A → ℂ} (h : IsLeftInvariantUnder F G (rationalImage F p) φ)
      (u : RationalGroupPoints F (fam.U M)) (x : A) :
      φ (map F (fam.U M) G p (rational F _ u) * x) = φ x :=
    h _ ((mem_rationalImage_iff p _).mpr ⟨u, rfl⟩) x
  obtain ⟨L, hLo, hL⟩ := hfS.2.2
  obtain ⟨L', hLo', hL'⟩ := hgS.2.2
  have hSmooth : IsAdelicSmoothFunction F G (f - g) := by
    refine ⟨hfS.1.sub hgS.1, fun b =>
      (InfinitePlotSmoothFunctions F G).sub_mem (hfS.2.1 b) (hgS.2.1 b),
      L ⊓ L', hLo.inter hLo', fun l hl x => ?_⟩
    exact congrArg₂ (· - ·) (hL l hl.1 x) (hL' l hl.2 x)
  have hInt {φ : A → ℂ} (hφ : Continuous φ) (hφR : IsLeftInvariantUnder F G (rationalImage F p) φ) :
      fam.HasIntegrableConstantTerm M φ :=
    integrable_subgroupConstantTermIntegrand p (fam.isUnipotentRadical M).1.smooth
      (fam.isUnipotentRadical M).1.connectedSpace (fam.isUnipotentRadical M).1.isUnipotent hφ hφR
  have hZero : fam.constantTerm M (f - g) = 0 := by
    rw [fam.constantTerm_sub_of_integrable (hInt hfS.1 hfR) (hInt hgS.1 hgR),
      fam.constantTerm_eq_self_of_unipotent_invariant M hgU, sub_self]
  have hDeriv (X : smoothModel F d) : fam.HasSiegelChamberGrowth j rho (D X (f - g)) := by
    have hD := hGrowth X
    have hCTD : fam.HasSiegelChamberGrowth j rho (fam.constantTerm M (D X f)) := by
      intro t Ω hΩ
      obtain ⟨Ω', hΩ', hTransfer⟩ := fam.exists_compact_siegelRightFactors_constantTerm j rho hsetup hrho M t Ω hΩ
      obtain ⟨m, C, hC, hBound⟩ := hD t Ω' hΩ'
      have hInvD : IsLeftInvariantUnder F G (rationalImage F p) (D X f) := by
        intro u hu x
        have he : (fun y : InfiniteAdelicGroupPoints F G => f ((u * x) * ofInfinite F G y)) =
            fun y => f (x * ofInfinite F G y) := by
          funext y
          rw [mul_assoc, hfR u hu]
        unfold D adelicDirectionalValue
        rw [he]
      exact ⟨m, C, hC, hTransfer (D X f) hInvD (fun a => C * Real.sqrt (δ a) * σ a ^ m) hBound⟩
    have hfSlice b := (isPlotSmooth_iff_contMDiff F G hsmooth _).mp (hfS.2.1 b)
    have hgSlice b := (isPlotSmooth_iff_contMDiff F G hsmooth _).mp (hgS.2.1 b)
    have hCom (x : A) : D X g x = fam.constantTerm M (D X f) x := by
      have hDiff := adelicUnipotentConstantTermDifferentiation p hsmooth
        (fam.isUnipotentRadical M).1.smooth (fam.isUnipotentRadical M).1.connectedSpace
        (fam.isUnipotentRadical M).1.isUnipotent L hLo f hfS.1 hfSlice (hRad hfR) hL
      have h := (hDiff.2 (finite F G x)).2 X (infinite F G x)
      rw [← adelicDirectionalValue_pair] at h
      change D X (subgroupConstantTerm F p f) x = subgroupConstantTerm F p (D X f) x
      simpa only [pair_projections] using h
    have hSub : D X (f - g) = D X f - D X g := by
      simpa only [adelicIteratedDirectionalValue_cons, adelicIteratedDirectionalValue_nil] using
        (StandardParabolicFamily.adelicIteratedDirectionalValue_sub_of_smoothSlices hsmooth [X] f g hfSlice hgSlice)
    rw [hSub, funext hCom]
    exact (fam.siegelChamberGrowthSubmodule j rho hN).sub_mem hD hCTD
  intro t Ω hΩ
  obtain ⟨m, C, hC, hBound⟩ := fam.exists_siegelRootDecay_of_maximalConstantTerm_eq_zero j rho hsmooth
    hsetup hN ⟨α.val, J.property α.property⟩ hSmooth
    (fun u x => congrArg₂ (· - ·) (hRad hfR u x) (hRad hgR u x)) hZero hDeriv t Ω hΩ
  refine ⟨m, C, hC, fun a ha w hw => ?_⟩
  change ‖(f - fam.constantTerm Q f) (aG a * w)‖ ≤
    C * (Real.sqrt (δ a) * relativeCharacterDecay j α.val a) * σ a ^ m
  rw [← hCT]
  exact (hBound a ha w hw).trans_eq (by dsimp only [σ, δ, aG]; ring)

end Langlands.Global
