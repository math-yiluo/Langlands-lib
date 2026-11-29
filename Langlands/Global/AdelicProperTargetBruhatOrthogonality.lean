import Langlands.Global.AdelicEqualLeviInducingPart
import Langlands.Global.AdelicFullSourceBruhatLeviRestriction
import Langlands.Global.AdelicNestedLeviRegularRegion
import Langlands.Global.AdelicNestedLeviSquareIntegrability
import Langlands.Global.AdelicLeviCompactFibreIntegrability
import Langlands.Global.AdelicProperEisensteinOrthogonalityStatement
import Langlands.Global.AdelicEisensteinRegularityPresentationComparison
import Langlands.Global.AdelicEisensteinConvergenceProof
import Langlands.Global.AdelicEisensteinFiniteCompactOperatorComparison
import Langlands.Global.AdelicImaginaryIntertwiningProperties
import Langlands.Analysis.Meromorphic.RootFactorizedExpansion

/-! # The proper-target Bruhat contribution to the weak pairing -/

noncomputable section

open CategoryTheory AlgebraicGeometry Filter MeasureTheory Set
open scoped CategoryTheory.MonObj Topology

set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Global

open GroupScheme AdelicGroupPoints Automorphic.GroupSchemeFunctions
  Langlands.Analysis.Meromorphic ImaginaryAxis StandardParabolicFamily

attribute [local instance] StandardParabolicFamily.isClosedImmersion_p

section FiniteSeries

variable {F : Type} [Field F] [NumberField F]
  {G P : GroupScheme (Spec (CommRingCat.of F))} {p : P ⟶ G}
  {C : Subgroup (AdelicGroupPoints F G)} (hC : IsIwasawaCompact p C)

/-- In a norm-one evaluation of an Eisenstein series, every rational-coset argument is
in the norm-one subgroup. A finite inducing expansion there gives a series expansion
whenever the finitely many comparison terms are summable. -/
private theorem eisensteinSeries_eq_sum_of_eqOn_normOne {k : ℕ}
    (φ : AdelicGroupPoints F G → ℂ) (v : Fin k → AdelicGroupPoints F G → ℂ)
    (a : Fin k → ℂ) (lam : ComplexCharacterParameter F P) (m : normOneSubgroup F G)
    (hφ : ∀ x : normOneSubgroup F G, φ x.val = ∑ i, a i * v i x.val)
    (hv : ∀ i, Summable (hC.eisensteinTerm (v i) lam m.val)) :
    hC.eisensteinSeries φ lam m.val = ∑ i, a i * hC.eisensteinSeries (v i) lam m.val := by
  have hterm (c : ParabolicRationalCosets F p) :
      hC.eisensteinTerm φ lam m.val c = ∑ i, a i * hC.eisensteinTerm (v i) lam m.val c := by
    let g : rationalSubgroup F G := c.out
    let x : normOneSubgroup F G :=
      ⟨g.val * m.val, (normOneSubgroup F G).mul_mem
        (rationalSubgroup_le_normOneSubgroup F G g.property) m.property⟩
    simp only [IsIwasawaCompact.eisensteinTerm, IsIwasawaCompact.parameterTwist]
    change φ x.val * hC.heightPower lam x.val = ∑ i, a i * (v i x.val * hC.heightPower lam x.val)
    rw [hφ, Finset.sum_mul]
    simp only [mul_assoc]
  unfold IsIwasawaCompact.eisensteinSeries
  simp_rw [hterm]
  rw [Summable.tsum_finsetSum]
  · simp only [tsum_mul_left]
  · exact fun i _ => (hv i).mul_left (a i)

end FiniteSeries

section Meromorphic

variable {F : Type} [Field F] [NumberField F]
  {G P M : GroupScheme (Spec (CommRingCat.of F))}
  {A : CommGroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]
  {p : P ⟶ G} {l : M ⟶ P} {a : A.toGrp ⟶ M}
  (r : ParabolicRootPresentation p l a) [Mono r.data.i.hom.hom.left]
  [Fintype (relativeWeylGroup r.data.i)] [Mono (CommGroupScheme.groupHom r.data.f).hom.hom.left]
  (hA : IsSplitTorus A.toGrp) (hT : IsSplitTorus r.data.T.toGrp)

omit [NumberField F] in
private theorem eq_sum_on_imaginary_of_regular {Ω : Type*} [AddCommGroup Ω] [Module ℂ Ω]
    (hG : IsConnectedReductive G) (e : ComplexCharacterParameter F P ≃ₗ[ℂ] Ω)
    {k : ℕ} (coefficient : Fin k → ComplexCharacterParameter F P → ℂ)
    (value : Fin k → Ω → ℂ) {f : ComplexCharacterParameter F P → ℂ}
    {D T : Set (ComplexCharacterParameter F P)} {V : Set Ω}
    (hD : range (imaginaryParameter F P) ⊆ D)
    (hTaxis : range (imaginaryParameter F P) ⊆ T)
    (hVaxis : ∀ lam ∈ range (imaginaryParameter F P), e lam ∈ V)
    (hf : IsMeromorphicInCoordinatesOn f D)
    (hcoef : ∀ i, IsMeromorphicInCoordinatesOn (coefficient i) T)
    (hvalue : ∀ i, IsMeromorphicInCoordinatesOn (value i) V)
    (R : ℝ) (hreg : ∀ lam, r.IsRegularParameter hA hT R lam →
      f lam = ∑ i, coefficient i lam * value i (e lam)) :
    ∀ lam ∈ range (imaginaryParameter F P), f lam = ∑ i, coefficient i lam * value i (e lam) := by
  let : FiniteDimensional ℂ (ComplexCharacterParameter F P) := hf.1
  let S := ⋂ _ : Fin k, T ∩ e ⁻¹' V
  have hm (i : Fin k) : IsMeromorphicInCoordinatesOn
      (fun lam => coefficient i lam * value i (e lam)) (T ∩ e ⁻¹' V) :=
    (hcoef i).mul ((hvalue i).comp_linearEquiv e)
  have hS : IsOpenDenseInCoordinates S :=
    isOpenDenseInCoordinates_iInter fun i => (hm i).isOpenDenseInCoordinates
  have hsum : IsMeromorphicInCoordinatesOn
      (fun lam => ∑ i, coefficient i lam * value i (e lam)) S :=
    isMeromorphicInCoordinatesOn_sum' Finset.univ hS fun i _ =>
      (hm i).congr_mono hS (iInter_subset _ i) fun _ _ => rfl
  intro lam hlam
  exact r.eqOn_of_regularParameter hA hT hG hf hsum R hreg
    ⟨hD hlam, mem_iInter.mpr fun _ => ⟨hTaxis hlam, hVaxis lam hlam⟩⟩

end Meromorphic

private theorem integrable_conjugate_sum_pairing {X : Type*} [MeasurableSpace X] (measure : Measure X)
    {k : ℕ} (a : Fin k → ℂ) (v : Fin k → X → ℂ) (test : X → ℂ)
    (h : ∀ i, Integrable (fun x => v i x * starRingEnd ℂ (test x)) measure ∧
      (∫ x, v i x * starRingEnd ℂ (test x) ∂measure) = 0) :
    Integrable (fun x => test x * starRingEnd ℂ (∑ i, a i * v i x)) measure ∧
      (∫ x, test x * starRingEnd ℂ (∑ i, a i * v i x) ∂measure) = 0 := by
  let f (i : Fin k) (x : X) := a i * (v i x * starRingEnd ℂ (test x))
  have hInt (i : Fin k) : Integrable (f i) measure := (h i).1.const_mul _
  have hZ (i : Fin k) : ∫ x, f i x ∂measure = 0 := by
    simp only [f, integral_const_mul, (h i).2, mul_zero]
  let t (x : X) := ∑ i, f i x
  have he : (fun x => test x * starRingEnd ℂ (∑ i, a i * v i x)) =
      fun x => starRingEnd ℂ (t x) := by
    funext x
    have h' : t x = (∑ i, a i * v i x) * starRingEnd ℂ (test x) := by
      simp only [t, f, Finset.sum_mul, mul_assoc]
    rw [h', map_mul]
    simp [mul_comm]
  rw [he]
  refine ⟨Complex.conjCLE.integrable_comp_iff.mpr (integrable_finsetSum _ fun i _ => hInt i), ?_⟩
  have hZero : ∫ x, t x ∂measure = 0 := by
    simp only [t, integral_finsetSum _ (fun i _ => hInt i), hZ, Finset.sum_const_zero]
  rw [integral_conj, hZero, map_zero]

/-- The orthogonality of proper Eisenstein series applies to the proper-target Bruhat pieces
using their intrinsic inducing vectors and their continuation from the common regular chamber. -/
def ProperTargetBruhatFromEisensteinStatement : Prop :=
  EisensteinImaginaryContinuationStatement → IntertwiningSquareIntegrableExpansionStatement →
  ProperEisensteinNormOneOrthogonalityStatement → ProperTargetBruhatOrthogonalityStatement

set_option maxHeartbeats 5000000 in
set_option synthInstance.maxHeartbeats 900000 in
theorem properTargetBruhatFromEisenstein : ProperTargetBruhatFromEisensteinStatement := by
  classical
  intro hCont hExpand hProper F _ _ G _ _ _ fam K hK hMax hLevi _ N d rho hN hρ hsG hcG
    I J φ hφ b w hLJlt r _ _ _ hA hT term D hAxis hTerm hReg hAuto n full
  let L := b.targetIndex w.val
  let t := (b.piece w.val).target
  let M := fam.M J
  let leviMap := map F M G (fam.l J ≫ fam.p J)
  let KM := K.comap leviMap.toMonoidHom
  let hKall := fam.isIwasawaCompact_index hK
  let hMin := hKall (fam.indexOfSimpleRoots ∅)
  let hI := hKall I
  let hL := hKall L
  let hMaxM : IsMaximalCompactSubgroup F M KM := hLevi J
  let hRedM := (fam.isCompatible J).levi.isConnectedReductive
  let ρM := (fam.l J ≫ fam.p J) ≫ rho
  let hsM := fam.leviSmooth J
  let hcM := adelicDifferentialCommutator_of_smooth F M hsM
  let : IsAffineHom M.X.hom := hRedM.isAffineHom
  let : IsClosedImmersion t.p.hom.hom.left := t.parabolic.isClosedSubgroup
  let : IsAffine t.P.X.left := isAffine_of_isAffineHom t.p.hom.hom.left
  have hρM : IsClosedSubgroup ρM := (((fam.isCompatible J).levi.isClosedSubgroup.comp
    (fam.isCompatible J).parabolic.isClosedSubgroup).comp hρ)
  obtain ⟨hKM, c, π, j, hπ, hConj, hj, hPr, hRestrict⟩ :=
    b.fullSourceBruhatLeviRestriction hKall hLevi w φ hφ.1.1
  let hLJ : L ≤ J := b.targetIndex_le w.val
  obtain ⟨U, l, u, hl, hlR, hu, _, hRange⟩ := t.nestedLeviStandardModel hLJ j hj
  have hRadical : SubgroupFunctor.range (u ≫ t.p ≫ fam.l J ≫ fam.p J) ≤
      SubgroupFunctor.range (fam.iU L ≫ fam.p L) := by
    rw [hRange]
    exact fun X => inf_le_right
  let rL := fam.standardPresentation L
  let hmul := rL.isIso_subgroupMultiplication fam.connectedReductive (fam.isUnipotentRadical L)
  obtain ⟨k, v, a, C, hv, hCAxis, hCoeff, R₁, hR₁⟩ :=
    hExpand F G (fam.P I) (fam.M I) (fam.U I) (fam.P L) (fam.M L) (fam.U L) (fam.A I) (fam.A L)
      (fam.p I) (fam.iU I) (fam.l I) (fam.a I) r hA hT
      (fam.p L) (fam.iU L) (fam.l L) (fam.a L) rL π (b.lift w.val).val c
      fam.connectedReductive (fam.isUnipotentRadical I) (fam.isUnipotentRadical L) hmul hπ hConj
      K hI hL rho hsG hcG φ hMax hρ hφ
  obtain ⟨R₀, hR₀⟩ := hReg
  let rI := fam.standardPresentation I
  let hAI := fam.isSplitTorus_splitComponent I
  let hAL := fam.isSplitTorus_splitComponent L
  let hTstd := fam.isSplitTorus_torus
  let : Finite (relativeWeylGroup fam.i) :=
    fam.connectedReductive.finite_relativeWeylGroup _ fam.maximalSplit
  let : Fintype (relativeWeylGroup fam.i) := Fintype.ofFinite _
  let : Mono (CommGroupScheme.groupHom (fam.f I)).hom.hom.left := rI.mono_groupHom_f
  let : Mono (CommGroupScheme.groupHom (fam.f L)).hom.hom.left := rL.mono_groupHom_f
  obtain ⟨R₂, hR₂⟩ := rootPresentationRegularityComparison F G (fam.P I) (fam.M I)
    (fam.P I) (fam.M I) (fam.A I) (fam.A I) (fam.p I) (fam.l I) (fam.a I) r
    (fam.p I) (fam.l I) (fam.a I) rI hA hT hAI hTstd fam.connectedReductive
    (𝟙 _) (Category.id_comp _) rfl rfl (max R₀ R₁)
  have hiM := (NestedLeviParabolic.standardLeviTorusData (fam := fam) (J := J)).1
  let : Mono (fam.torus J).hom.hom.left := hiM.isSplitSubtorus.mono
  let : Finite (relativeWeylGroup (fam.torus J)) := hRedM.finite_relativeWeylGroup _ hiM
  let : Fintype (relativeWeylGroup (fam.torus J)) := Fintype.ofFinite _
  let : Mono (t.standardRootPresentation j l hLJ hj hl hlR).data.i.hom.hom.left :=
    inferInstanceAs (Mono (fam.torus J).hom.hom.left)
  let : Fintype (relativeWeylGroup (t.standardRootPresentation j l hLJ hj hl hlR).data.i) :=
    inferInstanceAs (Fintype (relativeWeylGroup (fam.torus J)))
  let : Mono (CommGroupScheme.groupHom (t.standardRootPresentation j l hLJ hj hl hlR).data.f).hom.hom.left :=
    inferInstanceAs (Mono (CommGroupScheme.groupHom (fam.f L)).hom.hom.left)
  let : IsIso c := hConj.isIso
  obtain ⟨e₁, he₁⟩ := exists_weylParameter_linearEquiv (fam.l I) (fam.l L)
    (fam.isCompatible I).levi (fam.isCompatible L).levi c π hπ
  obtain ⟨e₂, he₂, heAxis₂⟩ := t.nestedLeviParameterRestriction j hLJ hj
  let e := e₁.trans e₂
  have he (lam : ComplexCharacterParameter F (fam.P I)) :
      e lam = parameterRestrict j (weylParameter (fam.l I) c π lam) := by
    change e₂ (e₁ lam) = _
    rw [← he₂, ← he₁]
    rfl
  have heAxis : MapsTo e (range (imaginaryParameter F (fam.P I))) (range (imaginaryParameter F t.P)) := by
    rintro _ ⟨x, rfl⟩
    rw [← heAxis₂]
    refine ⟨e₁ (imaginaryParameter F (fam.P I) x), ?_, rfl⟩
    change e₁.toLinearMap (imaginaryParameter F (fam.P I) x) ∈ _
    rw [he₁, weylParameter_imaginaryParameter]
    exact mem_range_self _
  let dK := compactHaarProbability F G K hK.isCompact
  let dM := normOneRationalQuotientHaarMeasure F M
  have hV : ∀ᵐ k0 : K ∂dK, ∀ i,
      IsSquareIntegrableInducedForm KM hKM.isCompact ρM hsM hcM t.p u l
        (fam.normalizedLeviFibre J (v i) k0.val) := by
    refine ae_all_iff.mpr fun i => ?_
    exact t.nestedLeviSquareIntegrability j l u hK.isCompact rho hsG hsM hcG hcM
      hLJ hj hl hu hRadical hN hρ hMax hMaxM (v i) (hv i)
  refine ⟨univ, isOpen_univ, dense_univ, fun x _ => ?_⟩
  let lam := imaginaryParameter F (fam.P I) (full x)
  have hlam : lam ∈ range (imaginaryParameter F (fam.P I)) := mem_range_self _
  have hx : realChart full (imaginarySlice x) = lam := by
    rw [show imaginarySlice x = (fun j => (x j : ℂ) * Complex.I) from funext fun _ => mul_comm _ _,
      realChart_I_mul]
  rw [hx]
  apply b.continuedBruhatOrthogonal_of_identityLeviPairings hK.isCompact rho hsG hcG w hMin r hA hT
    hφ hTerm R₀ hR₀ lam (hAxis hlam)
  intro ψ hψ
  obtain ⟨hΨauto, hΨ⟩ := fam.normalizedLeviTest J hK.isCompact rho hsG hsM hcG hcM
    hN hρ hMax hMaxM ψ hψ
  let I₀ := fam.squareIntegrablePairingIntegrand K J 1 ψ (term lam)
  have hfibre : ∀ᵐ k0 : K ∂dK, Integrable (fun q => I₀ (k0, q)) dM ∧
      ∫ q, I₀ (k0, q) ∂dM = 0 := by
    filter_upwards [hV, hΨ] with k0 hk0 hΨk
    let vM (i : Fin k) := fam.normalizedLeviFibre J (v i) k0.val
    obtain ⟨E, D', hEAxis, hEMer, hEReg⟩ := hCont F M t.P (fam.M L) U (fam.A L)
      t.p u l (fam.a L) (t.standardRootPresentation j l hLJ hj hl hlR) hAL hTstd hRedM hu
      KM hKM ρM hsM hcM hMaxM hρM k vM hk0
    have hSumm (i : Fin k) := eisensteinAbsoluteConvergence.exists_summable_eisensteinTerm
      (t.standardRootPresentation j l hLJ hj hl hlR) hAL hTstd hRedM hu hKM ρM hsM hcM hMaxM hρM
      (hk0 i).1
    choose R₃ hR₃ using hSumm
    choose R₄ hR₄ using hEReg
    obtain ⟨S, hS⟩ := (Set.finite_range fun i => max (R₃ i) (R₄ i)).bddAbove
    obtain ⟨R₅, hR₅⟩ := b.nestedLeviRegularRegion w.val t j l c π hLJ hj hl hlR hπ hConj S
    have hRegular : ∀ z, rI.IsRegularParameter hAI hTstd (max R₂ R₅) z →
        ∀ m : normOneSubgroup F M,
          term z (leviMap m.val * k0.val) = ∑ i, a i z * E i (e z) m.val := by
      intro z hz m
      have hz₂ := ParabolicRootPresentation.IsRegularParameter.mono rI hAI hTstd (le_max_left _ _) hz
      have hz₅ := ParabolicRootPresentation.IsRegularParameter.mono rI hAI hTstd (le_max_right _ _) hz
      have hrz : r.IsRegularParameter hA hT (max R₀ R₁) z := hR₂ z (by
        rwa [parameterRestrict_id, LinearMap.id_apply])
      have hregM := hR₅ z hz₅
      rw [← he] at hregM
      have hreg₃ (i : Fin k) := ParabolicRootPresentation.IsRegularParameter.mono
        (t.standardRootPresentation j l hLJ hj hl hlR) hAL hTstd
        ((le_max_left (R₃ i) (R₄ i)).trans (hS (mem_range_self i))) hregM
      have hreg₄ (i : Fin k) := ParabolicRootPresentation.IsRegularParameter.mono
        (t.standardRootPresentation j l hLJ hj hl hlR) hAL hTstd
        ((le_max_right (R₃ i) (R₄ i)).trans (hS (mem_range_self i))) hregM
      rw [hR₀ z (ParabolicRootPresentation.IsRegularParameter.mono r hA hT (le_max_left _ _) hrz),
        hRestrict z k0 m.val, ← he]
      have hE₀ (i : Fin k) := congrFun (hR₄ i (e z) (hreg₄ i)) m.val
      simp_rw [hE₀]
      refine eisensteinSeries_eq_sum_of_eqOn_normOne hKM _ vM (fun i => a i z) (e z) m
        (fun m' => ?_) (fun i => hR₃ i (e z) (hreg₃ i) m.val)
      simp only [vM, fam.normalizedLeviFibre_of_normOne, StandardParabolicFamily.leviFibre]
      exact hR₁ z (ParabolicRootPresentation.IsRegularParameter.mono r hA hT (le_max_right _ _) hrz) _
    have hEq (m : normOneSubgroup F M) :
        term lam (leviMap m.val * k0.val) = ∑ i, a i lam * E i (e lam) m.val :=
      eq_sum_on_imaginary_of_regular rI hAI hTstd fam.connectedReductive e a
        (fun i param => E i param m.val) hAxis hCAxis (fun z hz => hEAxis (heAxis hz))
        (hTerm _) hCoeff (fun i => hEMer i m.val) (max R₂ R₅) (fun z hz => hRegular z hz m) lam hlam
    obtain ⟨xM, hxM⟩ := heAxis hlam
    let ψM := fam.normalizedLeviFibre J ψ k0.val
    have hp (i : Fin k) := hProper F M t.P (fam.M L) U (fam.A L) t.p u l (fam.a L)
      (t.standardRootPresentation j l hLJ hj hl hlR) hAL hTstd hRedM hu (hPr hLJlt) KM hKM ρM
      hsM hcM hMaxM hρM (vM i) (hk0 i) (E i) D' hEAxis (hEMer i) ⟨R₄ i, hR₄ i⟩
      ψM (hΨauto k0).1 (hΨauto k0).2 hΨk xM 1
    let rep (q : NormOneRationalQuotient F M) := (q.out : normOneSubgroup F M)
    have hI₀ : (fun q => I₀ (k0, q)) = fun q =>
        ψM (rep q).val * starRingEnd ℂ (∑ i, a i lam * E i (e lam) (rep q).val) := by
      funext q
      simp only [I₀, squareIntegrablePairingIntegrand, map_one, one_mul, ψM]
      rw [hEq (rep q), fam.normalizedLeviFibre_of_normOne J ψ k0.val (rep q)]
      rfl
    rw [hI₀]
    apply integrable_conjugate_sum_pairing dM (fun i => a i lam)
      (fun i q => E i (e lam) (rep q).val) (fun q => ψM (rep q).val)
    intro i
    have hi := hp i
    unfold normOneCuspidalPairingIntegrand at hi
    simpa only [Subgroup.coe_one, mul_one, hxM, rep] using hi
  have hInt := (fam.leviCompactFibreIntegrability J hK.isCompact rho hsG hMax ψ (term lam)
    hψ.1 (hAuto (full x)) (hfibre.mono fun _ hk => hk.1)).2
  exact ⟨hInt, hfibre.mono fun _ hk => hk.2⟩

/-- The analytic prerequisites and the proper-series orthogonality give wave-packet
weak constant term orthogonality through the Bruhat expansion. -/
def WavePacketWeakConstantTermBruhatReductionStatement : Prop :=
  EisensteinMeromorphicContinuationStatement.{0} → EisensteinImaginaryContinuationStatement →
  WavePacketRapidDecayStatement → WeakConstantTermComponentPairingIntegrableStatement →
  EisensteinTemperedTruncationEstimateStatement → EisensteinWeakBruhatConstantTermStatement →
  IntertwiningSquareIntegrableExpansionStatement → ProperEisensteinNormOneOrthogonalityStatement →
  WavePacketWeakConstantTermOrthogonalityStatement

theorem wavePacketWeakConstantTermOrthogonality_of_bruhat :
    WavePacketWeakConstantTermBruhatReductionStatement := by
  intro hMero hCont hDecay hIntegrable hEstimate hBruhat hExpand hProper
  exact wavePacketWeakConstantTermOrthogonality_of_weylPresentation hMero hCont hDecay
    hIntegrable hEstimate (regularizedWeakPairingWeylAssembly
      (equalLeviInducingPartFromBruhat hBruhat hExpand
        (properTargetBruhatFromEisenstein hCont hExpand hProper)))

end Langlands.Global
