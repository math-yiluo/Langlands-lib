import Langlands.Global.AdelicProperEisensteinOrthogonalityStatement
import Langlands.Global.AdelicContinuedEisensteinCenterMonicEquation
import Langlands.Global.AdelicNormOneMonicPairing
import Langlands.Global.AdelicProperParabolicCentralRay
import Langlands.Global.AdelicEisensteinModulusLine
import Langlands.Global.AdelicNormOneSquareIntegrableLogMoments
import Langlands.Global.AdelicSplitCentreUnitaryCharacter

/-! # Proper Eisenstein norm-one orthogonality from analytic inputs -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory Set Filter
open scoped CategoryTheory.MonObj Topology Classical

set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Global

open GroupScheme AdelicGroupPoints Automorphic.GroupSchemeFunctions Langlands.Analysis.Meromorphic

section AlgebraicInputs

variable {F : Type} [Field F]
  {G P M U : GroupScheme (Spec (CommRingCat.of F))} {A : CommGroupScheme (Spec (CommRingCat.of F))}
  {p : P ⟶ G} {l : M ⟶ P} {a : A.toGrp ⟶ M} {iU : U ⟶ P}

private theorem matrixSize_pos_of_properParabolic {N : ℕ} (rho : MatrixRepresentation G (Fin N))
    (hρ : IsClosedSubgroup rho) (hp : SubgroupFunctor.range p ≠ ⊤) : 0 < N := by
  by_contra hn
  have hN : N = 0 := Nat.eq_zero_of_not_pos hn
  subst N
  apply hp
  apply SubgroupFunctor.ext
  intro T
  change (SubgroupFunctor.range p).carrier T = ⊤
  apply eq_top_iff.mpr
  intro x _
  let : IsClosedImmersion rho.hom.hom.left := hρ
  let : Mono rho.hom.hom := Over.mono_of_mono_left _
  have hx : x = (1 : T ⟶ G.X) := rho.pointMatrix_injective T (Subsingleton.elim _ _)
  rw [hx]
  exact ((SubgroupFunctor.range p).carrier T).one_mem

variable [IsAffineHom G.X.hom] [IsAffine G.X.left]

private theorem leviMultiplication_of_presentation (r : ParabolicRootPresentation p l a)
    (hG : IsConnectedReductive G) (hU : LeviSubgroup.IsGeometricUnipotentRadical iU) :
    IsIso (subgroupMultiplication l iU) := by
  let : Smooth G.X.hom := hG.smooth
  let ζ := CommGroupScheme.groupHom r.splitComponentCocharacter ≫ a ≫ l ≫ p
  let := r.isCompatible.parabolic.isClosedSubgroup.mono
  let := (r.isCompatible.levi.isClosedSubgroup.comp r.isCompatible.parabolic.isClosedSubgroup).mono
  let := (hU.1.isClosedSubgroup.comp r.isCompatible.parabolic.isClosedSubgroup).mono
  have hP : (Dynamic.parabolic ζ).IsRepresentedBy p :=
    ⟨Over.mono_of_mono_left _, r.parabolic_eq_splitComponentCocharacter⟩
  have hM : (Dynamic.centralizer ζ).IsRepresentedBy (l ≫ p) :=
    ⟨Over.mono_of_mono_left _, r.levi_eq_splitComponentCocharacter⟩
  have hu : (Dynamic.unipotent ζ).IsRepresentedBy (iU ≫ p) :=
    ⟨Over.mono_of_mono_left _, r.range_comp_radical_eq hU⟩
  exact Dynamic.isIso_subgroupMultiplication hP hM hu l iU rfl rfl

end AlgebraicInputs

/-- The norm-one proper-parabolic orthogonality of Delorme (4.6) follows from Fréchet-valued
meromorphic continuation, uniform temperedness on compact imaginary parameter sets, and the
Levi Schwartz estimate for square-integrable forms. -/
def ProperEisensteinNormOneOrthogonalityReductionStatement : Prop :=
  EisensteinMeromorphicContinuationStatement.{0} → EisensteinUniformTemperednessStatement →
  SquareIntegrableInducedFormLeviSchwartzStatement → ProperEisensteinNormOneOrthogonalityStatement

set_option maxHeartbeats 9500000 in
set_option synthInstance.maxHeartbeats 800000 in
theorem properEisensteinNormOneOrthogonalityReduction : ProperEisensteinNormOneOrthogonalityReductionStatement := by
  classical
  intro hMero hTempered hSch F _ _ G P M U A _ _ _ _ _ _ p _ iU l a r _ _ _ hA hT
  let : LocallyOfFiniteType P.X.hom := IsClosedSubgroup.locallyOfFiniteType (j := p)
    (inferInstance : IsClosedImmersion p.hom.hom.left)
  intro hG hU hProper K hK N d rho hsmooth hcalc hMax hρ φ hφ E D hAxis hE hReg ψ hψ hψZ hLp base z
  let GA := AdelicGroupPoints F G
  let Q := NormOneRationalQuotient F G
  let dG := normOneRationalQuotientHaarMeasure F G
  let rep (q : Q) := (q.out : normOneSubgroup F G).val
  let τ (q : Q) := rationalLogHeight F G rho (normOneQuotientInclusion F G q)
  let δ := parabolicModulusRealParameter F P
  let lam (t : ℝ) := imaginaryParameter F P (base + t • δ)
  have hlam (t : ℝ) : lam t ∈ D := hAxis (mem_range_self (base + t • δ))
  have hN := matrixSize_pos_of_properParabolic rho hρ hProper
  obtain ⟨e, hsM⟩ := r.isCompatible.levi.isConnectedReductive.exists_smoothOfRelativeDimension
  obtain ⟨c, C, hCs, hC0, hCadd, hCent, hSplit, hLog, hCpos⟩ :=
    properParabolicPositiveModulusRay r hG hProper hsM
  have hMul := leviMultiplication_of_presentation r hG hU
  obtain ⟨n, aZ, hMono⟩ := continuedEisensteinCenterMonicEquation hsmooth hcalc iU l r hA hT hK rho
    hMero hG hU hMul hN hρ hMax φ hφ hsM c C hCs hC0 hCadd hCent hSplit hLog
  let κ (t : ℝ) := complexParameterPairing F P (halfModulusParameter F P + lam t) C
  have hκ : Function.Injective κ := injective_monicScalar_modulusLine base C hCpos.ne'
  obtain ⟨ω, hCov⟩ := eisensteinModulusLineCovariance r hA hT hK hG φ hφ.2.1 E D hAxis hE hReg base
  let χ := parameterPower F G (imaginaryParameter F G ω)
  let ξ (z' : RestrictionSplitCentre.canonicalSubgroup F G) := χ z'.val
  have hξ (z' : RestrictionSplitCentre.canonicalSubgroup F G) : ‖ξ z'‖ = 1 :=
    ConstantTermDecay.norm_parameterPower_imaginaryParameter ω z'.val
  let ψ' (x : GA) := ψ x * χ x
  have hψ' := ambientImaginaryTwistAutomorphic rho hsmooth hcalc hMax hρ ω hψ
  have hψ'Cov (z' : RestrictionSplitCentre.canonicalSubgroup F G) (x : GA) : ψ' (z'.val * x) = ξ z' * ψ' x := by
    change ψ (z'.val * x) * χ (z'.val * x) = χ z'.val * (ψ x * χ x)
    rw [hψZ _ z'.property]
    have hχ := InducedInnerProductIntegrable.parameterPower_mul (imaginaryParameter F G ω) z'.val x
    change χ (z'.val * x) = χ z'.val * χ x at hχ
    rw [hχ]
    ring
  have hψOne (q : Q) : ψ' (rep q) = ψ (rep q) := by
    change ψ (rep q) * parameterPower F G (imaginaryParameter F G ω) (rep q) = _
    rw [InducedInnerProductIntegrable.parameterPower_of_characterLog_eq_zero _
      ((characterLog_eq_zero_iff F G _).mpr (q.out : normOneSubgroup F G).property), mul_one]
  have hMoments (m : ℕ) : MemLp (fun q : Q => ψ' (rep q) * ((τ q : ℝ) : ℂ) ^ m) 2 dG := by
    simp only [hψOne]
    exact normOneSquareIntegrableLogMoments hSch F G hG K rho hsmooth hcalc hMax hρ ψ hψ hψZ hLp m
  have hAuto (t : ℝ) := eisensteinHolomorphyAutomorphy iU r hA hT hK rho hsmooth hcalc hMero hG hU hMax
    hN hρ φ hφ.1 E D hE hReg (lam t) (hlam t)
  let f (t : ℝ) := ofRationalSmoothFunction F G (E (lam t)) (hAuto t).1 (hAuto t).2.1
  let g := ofRationalSmoothFunction F G ψ' hψ'.1 hψ'.2.1
  let ev := finitePlotSmoothEvaluation F G
  have hEvalF (t : ℝ) : ev (f t) = E (lam t) := rfl
  have hEvalG : ev g = ψ' := rfl
  have hEquation (t : ℝ) : adelicEnvelopingAction F G hsmooth hcalc
      (monicCenterOperator hsmooth aZ (κ t)) (f t) = 0 := by
    apply finitePlotSmoothSlice_injective F G
    funext b
    change finitePlotSmoothSlice F G b (finitePlotSmoothEnvelopingAction F G hsmooth hcalc
      (monicCenterOperator hsmooth aZ (κ t)) (f t)) = finitePlotSmoothSlice F G b 0
    rw [finitePlotSmoothSlice_envelopingAction, map_zero]
    exact (hMono E D hE hReg (lam t) (hlam t)).2 b (finitePlotSmoothSlice F G b (f t)).property
  let I := Icc (-1 : ℝ) 1
  have hI : I ∈ 𝓝 (0 : ℝ) := Icc_mem_nhds (by norm_num) (by norm_num)
  let : Module.Finite ℤ (rationalCharacters P) := (r.rationalCharacters_free_finite hG).2
  let : FiniteDimensional ℝ (RealCharacterParameter F P) := Module.Finite.base_change ℤ ℝ _
  let : Module.Free ℝ (RealCharacterParameter F P) := Module.Free.of_divisionRing ℝ _
  let m := Module.finrank ℝ (RealCharacterParameter F P)
  let eR : (Fin m → ℝ) ≃ₗ[ℝ] RealCharacterParameter F P :=
    (Module.finBasis ℝ (RealCharacterParameter F P)).equivFun.symm
  let x (t : ℝ) := eR.symm base + t • eR.symm δ
  have hx : Continuous x := continuous_const.add (continuous_id.smul continuous_const)
  have hxE (t : ℝ) : eR (x t) = base + t • δ := by
    simp only [x, map_add, map_smul, LinearEquiv.apply_symm_apply]
  let B := x '' I
  have hB : IsCompact B := isCompact_Icc.image hx
  have hTempLine : HasUniformSiegelTemperedBound rho (fun t : I => ev (f t.val)) := by
    obtain ⟨k, hk⟩ := hTempered F G P M U A p iU l a r hA hT hG hU K hK rho hsmooth hcalc φ hMax hρ hφ
      E D hAxis hE hReg m eR B hB
    refine ⟨k, fun T i ν T₀ j hSetup u Ω hΩ => ?_⟩
    obtain ⟨L, hL⟩ := hk T i ν T₀ j hSetup u Ω hΩ
    refine ⟨L, fun s b hb v hv => ?_⟩
    have hs : x s.val ∈ B := mem_image_of_mem x s.property
    simpa only [hxE, ← show lam s.val = imaginaryParameter F P (base + s.val • δ) from rfl, one_mul, hEvalF] using
      hL (x s.val) hs 1 (Subgroup.one_mem _) b hb v hv
  let : FiniteDimensional ℂ (ComplexCharacterParameter F P) := (hE 1).1
  obtain ⟨mC, eC, y, hy, hyE⟩ := exists_imaginary_coordinates eR
  have hCont (g₀ : GA) : ContinuousOn (fun t => ev (f t) g₀) I := by
    have hd := differentiableOn_of_isHolomorphicOn ((hE g₀).2 mC eC).2.2.1
    have hmap : MapsTo (y ∘ x) I (eC ⁻¹' D) := by
      intro t _
      change eC (y (x t)) ∈ D
      rw [hyE, hxE]
      exact hlam t
    have h := hd.continuousOn.comp (hy.comp hx).continuousOn hmap
    exact h.congr fun t _ => by
      change ev (f t) g₀ = E (eC (y (x t))) g₀
      rw [hEvalF, hyE, hxE]
  have hresult := normOneMonicPairingOrthogonality hsmooth hcalc rho K hG hMax hρ hN I hI f g
    (fun t _ => hEvalF t ▸ hAuto t) (hEvalG ▸ hψ') hTempLine hCont ξ hξ
    (fun t _ z' x₀ => by rw [hEvalF]; exact hCov t z' x₀)
    (fun z' x₀ => by rw [hEvalG]; exact hψ'Cov z' x₀)
    (fun j => by rw [hEvalG]; exact hMoments j) n aZ κ hκ (fun t _ => hEquation t)
  let J (q : Q) := ev (f 0) (rep q) * starRingEnd ℂ (ev g (rep q))
  have hBase : lam 0 = imaginaryParameter F P base := by simp [lam]
  have hEq : normOneCuspidalPairingIntegrand (E (imaginaryParameter F P base)) ψ z.val =
      fun q => ξ z * J q := by
    funext q
    have hz := Subgroup.mem_center_iff.mp (RestrictionSplitCentre.canonicalSubgroup_le_center F G z.property)
      (rep q)
    change E (imaginaryParameter F P base) (rep q * z.val) * starRingEnd ℂ (ψ (rep q)) = _
    rw [show J q = ev (f 0) (rep q) * starRingEnd ℂ (ev g (rep q)) from rfl,
      hEvalF, hEvalG, hψOne, ← hBase, hz]
    change E (lam 0) (z.val * rep q) * starRingEnd ℂ (ψ (rep q)) = _
    rw [hCov 0 z (rep q), mul_assoc]
  change Integrable (normOneCuspidalPairingIntegrand (E (imaginaryParameter F P base)) ψ z.val) dG ∧
    (∫ q, normOneCuspidalPairingIntegrand (E (imaginaryParameter F P base)) ψ z.val q ∂dG) = 0
  rw [hEq]
  exact ⟨hresult.1.const_mul _, by rw [integral_const_mul, hresult.2, mul_zero]⟩

end Langlands.Global
