import Langlands.Global.AdelicWavePacketCompactCutoffs
import Langlands.Global.AdelicEisensteinFamilyCompactChange
import Langlands.Global.AdelicEisensteinFamilyLinearity
import Langlands.Global.AdelicEisensteinImaginaryJointContinuityReduction
import Langlands.Global.AdelicEisensteinUnitaryExponentReduction
import Langlands.Global.AdelicEisensteinImaginaryContinuation
import Langlands.Global.AdelicIwasawaCompatibleMeasureProof
import Langlands.Global.AdelicIntertwiningElementaryChainStatement
import Langlands.Global.AdelicParabolicConstantTermAutomorphy
import Langlands.Global.AdelicEisensteinFamilyStandardSource

/-! # Continuation of the compact change for the constant term -/

noncomputable section

open AlgebraicGeometry CategoryTheory MeasureTheory
open scoped CategoryTheory.MonObj

set_option autoImplicit false

namespace Langlands.Global.StandardParabolicFamily

open GroupScheme AdelicGroupPoints Automorphic.GroupSchemeFunctions
  Langlands.Analysis.Meromorphic Langlands.Group.RelativeWeylIndexing WavePacketCompactChange

variable {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  {fam : StandardParabolicFamily F G} {I : StandardIndex F G fam.i fam.ν}
  (J : StandardIndex F G fam.i fam.ν) [Fintype (relativeWeylGroup fam.i)]
  {K L : Subgroup (AdelicGroupPoints F G)}
  (hK : IsIwasawaCompact (fam.p I) K) (hL : IsIwasawaCompact (fam.p I) L)
  {N d : ℕ} (rho : MatrixRepresentation G (Fin N))
  (hsmooth : SmoothOfRelativeDimension d G.X.hom)

local instance : Mono fam.i.hom.hom.left := fam.maximalSplit.isSplitSubtorus.mono
local instance : Mono (CommGroupScheme.groupHom (fam.f I)).hom.hom.left :=
  (fam.rootPresentation I).mono_groupHom_f

local notation "r" => fam.rootPresentation I
set_option quotPrecheck false in
local notation "hA" => (fam.isCompatible I).splitComponent.1.1.1
set_option quotPrecheck false in
local notation "hT" => fam.maximalSplit.isSplitSubtorus.1
local notation "Param" => ComplexCharacterParameter F (fam.P I)
local notation "RealParam" => RealCharacterParameter F (fam.P I)
local notation "GA" => AdelicGroupPoints F G
local notation "Fun" => GA → ℂ
local notation "calc" => adelicDifferentialCommutator_of_smooth F G hsmooth
local notation "imag" => imaginaryParameter F (fam.P I)

set_option maxHeartbeats 1800000 in
/-- After the archimedean translation matching the compacts, the continued
constant term is a finite sum of continued constant terms for the second
compact. The inducing forms are square integrable and the weights are
smooth of modulus one on the imaginary axis. -/
def ConstantTermCompactChangeContinuationStatement : Prop :=
  EisensteinImaginaryContinuationStatement → EisensteinJointRootHyperplaneStatement.{0} →
  IsClosedSubgroup rho →
  IsMaximalCompactSubgroup F G K → IsMaximalCompactSubgroup F G L →
  ∀ (b : InfiniteAdelicGroupPoints F G),
    (K.comap (ofInfinite F G).toMonoidHom).map (MulAut.conj b).toMonoidHom =
      L.comap (ofInfinite F G).toMonoidHom →
  ∀ (φ : Fun), IsSquareIntegrableInducedForm K hK.isCompact rho hsmooth calc
    (fam.p I) (fam.iU I) (fam.l I) φ →
  ∀ (E : Param → Fun) (D : Set Param),
    Set.range imag ⊆ D →
    (∀ g, IsMeromorphicInCoordinatesOn (fun lam => E lam g) D) →
    (∃ R, ∀ lam, (r).IsRegularParameter hA hT R lam → E lam = hK.eisensteinSeries φ lam) →
  ∀ {n : ℕ} (e : (Fin n → ℝ) ≃ₗ[ℝ] RealParam),
  ∃ (q : ℕ) (v : Fin q → Fun) (EL : Fin q → Param → Fun) (DL : Set Param)
    (weight : Fin q → (Fin n → ℝ) → ℂ),
    (∀ u, IsSquareIntegrableInducedForm L hL.isCompact rho hsmooth calc
      (fam.p I) (fam.iU I) (fam.l I) (v u)) ∧
    IsEisensteinContinuation hL (r) hA hT v EL DL ∧
    (∀ u, ContDiff ℝ (⊤ : ℕ∞) (weight u)) ∧
    (∀ u x, ‖weight u x‖ = 1) ∧
    ∀ x g, fam.constantTerm J (E (imag (e x))) (g * ofInfinite F G b) =
      ∑ u, weight u x * fam.constantTerm J (EL u (imag (e x))) g

set_option maxHeartbeats 5100000 in
theorem constantTermCompactChangeContinuation :
    fam.ConstantTermCompactChangeContinuationStatement J hK hL rho hsmooth := by
  classical
  intro hCont hJoint hrho hKmax hLmax b hinf φ hφ E D hD hE hEreg n e
  let : IsClosedImmersion (fam.p I).hom.hom.left := fam.isClosedImmersion_p I
  let : IsClosedImmersion (fam.iU I ≫ fam.p I).hom.hom.left := fam.closedU I
  let : IsClosedImmersion (fam.iU J ≫ fam.p J).hom.hom.left := fam.closedU J
  let : FiniteDimensional ℂ Param := (hE 1).1
  let s := ofInfinite F G b
  obtain ⟨q, u, hu, hucover, hcut⟩ :=
    exists_cutoff_family (iU := fam.iU I) (l := fam.l I) hK hL b hKmax hLmax hinf rho hsmooth calc
  have hG := fam.connectedReductive
  have hU := fam.isUnipotentRadical I
  have hl := (fam.isCompatible I).levi
  let : Smooth G.X.hom := hG.smooth
  let : IsIso (subgroupMultiplication (fam.l I) (fam.iU I)) := (r).isIso_subgroupMultiplication_of_radical hU
  let π := leviRetraction (fam.l I) (fam.iU I) hU.1.isNormal
  have hlπ : fam.l I ≫ π = 𝟙 (fam.M I) := levi_comp_leviRetraction (fam.l I) (fam.iU I) hU.1.isNormal
  obtain ⟨μK, hμKhaar, hμK⟩ := iwasawaCompatibleMeasureExistence F G (fam.P I) (fam.M I) (fam.U I)
    (fam.A I) (fam.p I) (fam.iU I) (fam.l I) (fam.a I) (r) hG hU K hK hKmax
  obtain ⟨μL, hμLhaar, hμL⟩ := iwasawaCompatibleMeasureExistence F G (fam.P I) (fam.M I) (fam.U I)
    (fam.A I) (fam.p I) (fam.iU I) (fam.l I) (fam.a I) (r) hG hU L hL hLmax
  let : μK.IsHaarMeasure := hμKhaar
  let : μL.IsHaarMeasure := hμLhaar
  let bump : ContDiffBump (0 : Fin n → ℝ) := ⟨1, 2, one_pos, one_lt_two⟩
  let β := bump.normed volume
  have hβne : ∃ y, β y ≠ 0 := by
    by_contra! hzero
    have h1 : ∫ y, β y = 1 := bump.integral_normed
    simp [hzero] at h1
  let v (i : Fin q) := cutoff hK hL s (u i) φ
  have hv (i : Fin q) : IsSquareIntegrableInducedForm L hL.isCompact rho hsmooth calc
      (fam.p I) (fam.iU I) (fam.l I) (v i) :=
    squareIntegrable_cutoff hK hL hG hl hU (fam.isCompatible I).splitComponent hA hlπ μK μL hμK hμL
      e bump.continuous_normed bump.hasCompactSupport_normed hβne hφ (hcut hφ.1 i)
  obtain ⟨EL, DL, hEL⟩ := hCont F G (fam.P I) (fam.M I) (fam.U I) (fam.A I)
    (fam.p I) (fam.iU I) (fam.l I) (fam.a I) (r) hA hT hG hU L hL
    rho hsmooth calc hLmax hrho q v hv
  obtain ⟨i₀, -⟩ := hucover 1
  have hDL := (hEL.2.1 i₀ 1).isOpenDenseInCoordinates
  let phase (i : Fin q) := coefficient (u i)
  have hEq (lam : Param) (hlam : lam ∈ D ∩ DL) (g : GA) :
      E lam (g * s) = ∑ i, phase i lam * EL i lam g := by
    have hmero : IsMeromorphicInCoordinatesOn (fun lam => ∑ i, phase i lam * EL i lam g) DL :=
      UnitaryExponent.isMeromorphicInCoordinatesOn_finsetSum Finset.univ hDL
        (f := fun i lam => phase i lam * EL i lam g)
        (fun i _ => by
          simpa only [phase, coefficient, complexParameterPairingAt, LinearMap.coe_mk, AddHom.coe_mk, mul_comm]
            using (hEL.2.1 i g).mul_exp (complexParameterPairingAt (u i)))
    obtain ⟨R₀, hR₀⟩ := hEreg
    choose R hR using hEL.2.2
    choose A hAsum using fun i : Fin q =>
      eisensteinAbsoluteConvergence.exists_summable_eisensteinTerm (r) hA hT hG hU hL rho hsmooth
        calc hLmax hrho (hv i).1
    let B := max R₀ (∑ i, max 0 (max (R i) (A i)))
    have hB (i : Fin q) : max (R i) (A i) ≤ B :=
      (le_max_right 0 _).trans ((Finset.single_le_sum (f := fun i => max 0 (max (R i) (A i)))
        (fun _ _ => le_max_left _ _) (Finset.mem_univ i)).trans (le_max_right _ _))
    refine (r).eqOn_of_regularParameter hA hT hG (hE (g * s)) hmero B ?_ hlam
    intro z hz
    rw [hR₀ z (isRegularParameter_mono (r) hA hT (le_max_left _ _) hz)]
    simp_rw [fun i => hR i z (isRegularParameter_mono (r) hA hT ((le_max_left _ _).trans (hB i)) hz)]
    have hterm (c : ParabolicRationalCosets F (fam.p I)) :
        hK.eisensteinTerm φ z (g * s) c = ∑ i, phase i z * hL.eisensteinTerm (v i) z g c := by
      unfold IsIwasawaCompact.eisensteinTerm
      rw [← mul_assoc]
      exact parameterTwist_cutoff hK hL hu hucover φ z _
    unfold IsIwasawaCompact.eisensteinSeries
    simp_rw [hterm]
    rw [Summable.tsum_finsetSum]
    · simp only [tsum_mul_left]
    · exact fun i _ => (hAsum i z (isRegularParameter_mono (r) hA hT
        ((le_max_right _ _).trans (hB i)) hz) g).mul_left _
  let weight (i : Fin q) (x : Fin n → ℝ) := phase i (imag (e x))
  let ell (i : Fin q) : (Fin n → ℝ) →ₗ[ℝ] ℝ :=
    ((realParameterPairing F (fam.P I)).flip (u i)).comp e.toLinearMap
  have hweight (i : Fin q) (x : Fin n → ℝ) : weight i x = Complex.exp ((ell i x : ℂ) * Complex.I) :=
    congrArg Complex.exp (ChamberDecay.complexParameterPairing_imaginaryParameter (e x) (u i))
  refine ⟨q, v, EL, DL, weight, hv, hEL, ?_, ?_, ?_⟩
  · intro i
    rw [show weight i = _ from funext (hweight i)]
    exact Complex.contDiff_exp.comp
      ((Complex.ofRealCLM.contDiff.comp (ell i).toContinuousLinearMap.contDiff).mul contDiff_const)
  · intro i x
    rw [hweight, Complex.norm_exp]
    simp [Complex.mul_re]
  · intro x g
    let lam := imag (e x)
    have hlam : lam ∈ D ∩ DL := ⟨hD ⟨e x, rfl⟩, hEL.1 ⟨e x, rfl⟩⟩
    have hjoin (i : Fin q) := eisensteinImaginaryJointContinuityReduction hJoint
      F G (fam.P I) (fam.M I) (fam.U I) (fam.A I) (fam.p I) (fam.iU I) (fam.l I)
      (fam.a I) (r) hA hT hG hU L hL rho hsmooth calc (v i) hLmax hrho (hv i)
      (EL i) DL hEL.1 (hEL.2.1 i) (hEL.2.2 i) n e
    have hcont (i : Fin q) : Continuous (EL i lam) := (hjoin i).comp (continuous_const.prodMk continuous_id)
    have hrat (i : Fin q) := eisensteinContinuation_leftRationalInvariant hL (hv i).1.1 hU
      (r) hA hT hG (hEL.2.1 i) (hEL.2.2 i) hlam.2
    change subgroupConstantTerm F (fam.iU J ≫ fam.p J) (E lam) (g * s) = _
    rw [← subgroupConstantTerm_rightTranslate _ (E lam) s g, funext (hEq lam hlam)]
    exact congrFun (fam.constantTerm_finset_sum J Finset.univ (fun i => weight i x) (fun i => EL i lam)
      (fun i _ => fam.integrable_constantTermIntegrand_of_rationalInvariant J (hcont i) (hrat i))) g

end Langlands.Global.StandardParabolicFamily
