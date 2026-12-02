import Langlands.Global.AdelicProperTargetBruhatOrthogonality

/-! # On-axis forms of the proper-target Bruhat orthogonality and the equal-Levi inducing part

`ProperTargetBruhatOrthogonalityStatement` and `EqualLeviEisensteinInducingPartStatement`
assert their conclusions on some open dense set of real chart points. The proof
`properTargetBruhatFromEisenstein` takes the whole chart space as that set, and the set in
`equalLeviInducingPartFromBruhat` is the intersection of the sets supplied for the finitely
many proper-target terms. This file states the forms that hold at every point of the
imaginary axis, derives each dense-set form from its on-axis form, and proves the on-axis forms
from the same inputs by the same arguments (Delorme 2023, §4.1, (4.1)–(4.3), and §4.2, (4.6)).
-/

noncomputable section

open CategoryTheory AlgebraicGeometry Filter MeasureTheory Set
open scoped CategoryTheory.MonObj Topology

set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Global

open GroupScheme AdelicGroupPoints Automorphic.GroupSchemeFunctions
  Langlands.Analysis.Meromorphic ImaginaryAxis StandardParabolicFamily
  AdelicSiegelFactors Langlands.Aubert.General.RationalPointFamily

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

/-- **On-axis form of the proper-target Bruhat orthogonality.** The hypotheses are those of
`ProperTargetBruhatOrthogonalityStatement`; the conclusion holds at every point
`imaginaryParameter x` of the imaginary axis instead of a dense open set of chart points. -/
def OnAxisProperTargetBruhatOrthogonalityStatement : Prop :=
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
    (P Q : StandardIndex F G fam.i fam.ν) (φ : AdelicGroupPoints F G → ℂ),
  IsSquareIntegrableInducedForm K hK.isCompact rho hsmooth hcalc (fam.p P) (fam.iU P) (fam.l P) φ →
  ∀ (b : fam.StandardBruhatConstantTermData P Q) (w : b.FullSourceIndex), b.targetIndex w.val < Q →
  ∀ (r : ParabolicRootPresentation (fam.p P) (fam.l P) (fam.a P))
    (_ : Mono r.data.i.hom.hom.left) (_ : Fintype (relativeWeylGroup r.data.i))
    (_ : Mono (CommGroupScheme.groupHom r.data.f).hom.hom.left)
    (hA : IsSplitTorus (fam.A P).toGrp) (hT : IsSplitTorus r.data.T.toGrp)
    (term : ComplexCharacterParameter F (fam.P P) → AdelicGroupPoints F G → ℂ)
    (D : Set (ComplexCharacterParameter F (fam.P P))),
    range (imaginaryParameter F (fam.P P)) ⊆ D →
    (∀ g, IsMeromorphicInCoordinatesOn (fun lam => term lam g) D) →
    (∃ R : ℝ, ∀ lam, r.IsRegularParameter hA hT R lam → term lam = b.summand
      (fam.isIwasawaCompact_index hK (fam.indexOfSimpleRoots ∅)) w.val φ lam) →
    (∀ x : RealCharacterParameter F (fam.P P),
      fam.IsAutomorphicOn hsmooth (K.comap (ofInfinite F G).toMonoidHom) rho Q
        (term (imaginaryParameter F (fam.P P) x))) →
    ∀ x : RealCharacterParameter F (fam.P P),
      fam.IsSquareIntegrableOrthogonal K hK.isCompact rho hsmooth hcalc Q
        (term (imaginaryParameter F (fam.P P) x))

/-- The on-axis form gives the dense-set form, with the whole chart space as the dense set. -/
theorem properTargetBruhatOrthogonality_of_onAxis
    (h : OnAxisProperTargetBruhatOrthogonalityStatement) :
    ProperTargetBruhatOrthogonalityStatement := by
  intro F _ _ G _ _ _ fam K hK hMax hLevi hTorus N d rho hN hρ hsG hcG P Q φ hφ b w hlt
    r hi hW hF hA hT term D hAxis hTerm hReg hAuto n full
  refine ⟨univ, isOpen_univ, dense_univ, fun x _ => ?_⟩
  have hx : realChart full (imaginarySlice x) = imaginaryParameter F (fam.P P) (full x) := by
    rw [show imaginarySlice x = (fun j => (x j : ℂ) * Complex.I) from funext fun _ => mul_comm _ _,
      realChart_I_mul]
  rw [hx]
  exact h F G fam K hK hMax hLevi hTorus rho hN hρ hsG hcG P Q φ hφ b w hlt r hi hW hF hA hT
    term D hAxis hTerm hReg hAuto (full x)

/-- The continuation of Eisenstein series on the imaginary axis, the finite intertwining
expansion and the orthogonality of proper Eisenstein series give the on-axis proper-target
Bruhat orthogonality. -/
def OnAxisProperTargetBruhatFromEisensteinStatement : Prop :=
  EisensteinImaginaryContinuationStatement → IntertwiningSquareIntegrableExpansionStatement →
  ProperEisensteinNormOneOrthogonalityStatement → OnAxisProperTargetBruhatOrthogonalityStatement

set_option maxHeartbeats 5000000 in
set_option synthInstance.maxHeartbeats 900000 in
/-- The proof of `properTargetBruhatFromEisenstein`, evaluated at a single point of the imaginary
axis. -/
theorem onAxisProperTargetBruhatFromEisenstein : OnAxisProperTargetBruhatFromEisensteinStatement := by
  classical
  intro hCont hExpand hProper F _ _ G _ _ _ fam K hK hMax hLevi _ N d rho hN hρ hsG hcG
    I J φ hφ b w hLJlt r _ _ _ hA hT term D hAxis hTerm hReg hAuto x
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
  let lam := imaginaryParameter F (fam.P I) x
  have hlam : lam ∈ range (imaginaryParameter F (fam.P I)) := mem_range_self _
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
    hψ.1 (hAuto x) (hfibre.mono fun _ hk => hk.1)).2
  exact ⟨hInt, hfibre.mono fun _ hk => hk.2⟩

section Piece

variable {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  {fam : StandardParabolicFamily F G} {P Q : StandardIndex F G fam.i fam.ν}
  (b : fam.StandardBruhatConstantTermData P Q)
  {K : Subgroup (AdelicGroupPoints F G)} (hK : IsIwasawaCompact (fam.p fam.bot) K)
  {N d : ℕ} (rho : MatrixRepresentation G (Fin N))
  (hsmooth : SmoothOfRelativeDimension d G.X.hom) (hcalc : AdelicDifferentialCommutator F G hsmooth)
  {φ : AdelicGroupPoints F G → ℂ}
  (r : ParabolicRootPresentation (fam.p P) (fam.l P) (fam.a P))
  [Mono r.data.i.hom.hom.left] [Fintype (relativeWeylGroup r.data.i)]
  [Mono (CommGroupScheme.groupHom r.data.f).hom.hom.left]
  (hA : IsSplitTorus (fam.A P).toGrp) (hT : IsSplitTorus r.data.T.toGrp)

local notation "Fun" => (AdelicGroupPoints F G → ℂ)
local notation "Param" => ComplexCharacterParameter F (fam.P P)
local notation "Imaginary" => range (imaginaryParameter F (fam.P P))
local notation "Weyl" => relativeWeylGroup fam.i
local notation "hP" => fam.isIwasawaCompact_index hK P
local notation "hQ" => fam.isIwasawaCompact_index hK Q
local notation "hMin" => fam.isIwasawaCompact_index hK (fam.indexOfSimpleRoots ∅)

set_option maxHeartbeats 1800000 in
set_option synthInstance.maxHeartbeats 400000 in
private theorem equalLeviPieceFamily (hExp : IntertwiningSquareIntegrableExpansionStatement)
    (hMax : IsMaximalCompactSubgroup F G K) (hRho : IsClosedSubgroup rho)
    (hφ : IsSquareIntegrableInducedForm K hK.isCompact rho hsmooth hcalc (fam.p P) (fam.iU P) (fam.l P) φ)
    (w : (b.withIdentityLift).EqualLeviIndex) (term : Param → Fun) (D : Set Param)
    (hD : Imaginary ⊆ D) (hTerm : ∀ g, IsMeromorphicInCoordinatesOn (fun t => term t g) D)
    (hReg : ∃ R : ℝ, ∀ t, r.IsRegularParameter hA hT R t → term t = (b.withIdentityLift).summand hMin w.val.val φ t) :
    ∃ (c : fam.M Q ⟶ fam.M P) (π : fam.P Q ⟶ fam.M Q)
      (k : ℕ) (v : Fin k → Fun) (a : Fin k → Param → ℂ) (T : Set Param),
      fam.l Q ≫ π = 𝟙 (fam.M Q) ∧
      IsWeylConjugation (fam.p P) (fam.l P) (fam.p Q) (fam.l Q) ((b.withIdentityLift).lift w.val.val).val c ∧
      (∀ i, IsSquareIntegrableInducedForm K hK.isCompact rho hsmooth hcalc
        (fam.p Q) (fam.iU Q) (fam.l Q) (v i)) ∧
      Imaginary ⊆ T ∧ IsOpenDenseInCoordinates T ∧
      (∀ i, IsMeromorphicInCoordinatesOn (a i) T) ∧
      (w.val.val.val = 1 → k = 1 ∧ ∀ i, v i = φ ∧ ∀ t, a i t = 1) ∧
      ∀ t ∈ Imaginary, term t = ∑ i, a i t • (hQ).parameterTwist (v i) (weylParameter (fam.l P) c π t) := by
  by_cases hw : w.val.val.val = 1
  · have hQP : Q = P := by
      apply Subtype.ext
      have hh := ((b.withIdentityLift).fullEndpoints_iff w.val.val).mp ⟨w.val.property, w.property⟩
      rw [hw, inv_one, map_one] at hh
      exact (Set.image_id _).symm.trans hh
    subst Q
    have he := (b.withIdentityLift).eq_identityIndex w hw
    subst w
    let π := ((fam.standardNestedLeviParabolic P P le_rfl).some).projection
    have hπ : fam.l P ≫ π = 𝟙 (fam.M P) :=
      ((fam.standardNestedLeviParabolic P P le_rfl).some).section_projection
    have hLift : ((b.withIdentityLift).lift (b.withIdentityLift).identityIndex.val.val).val = 1 :=
      congrArg Subtype.val (b.withIdentityLift_lift_of_eq_one (b.withIdentityLift).identityIndex.val.val rfl)
    have hConj : IsWeylConjugation (fam.p P) (fam.l P) (fam.p P) (fam.l P)
        ((b.withIdentityLift).lift (b.withIdentityLift).identityIndex.val.val).val (𝟙 (fam.M P)) := by
      refine ⟨inferInstance, ?_⟩
      rw [hLift, ← G.innerIso_inv_hom, inv_one, G.innerIso_one_hom, Category.comp_id, Category.id_comp]
    obtain ⟨R, hR⟩ := hReg
    have hF : FiniteDimensional ℂ Param := (hTerm 1).1
    refine ⟨𝟙 _, π, 1, fun _ => φ, fun _ _ => 1, univ, hπ, hConj, fun _ => hφ,
      subset_univ _, isOpenDenseInCoordinates_univ, fun _ => isMeromorphicInCoordinatesOn_const 1,
      fun _ => ⟨rfl, fun _ => ⟨rfl, fun _ => rfl⟩⟩, ?_⟩
    intro t ht
    rw [weylParameter_one_self r π hπ, LinearMap.id_apply]
    simpa using b.continuedIdentitySummand_eq_twist hMin hP r hA hT hφ.1.2.1.1 hφ.1.1 hφ.2.1
      hD hTerm R hR t ht
  · obtain ⟨c, π, k, v, a, T, hπ, hConj, hv, hAxis, hTopen, ha, hEq⟩ :=
      (b.withIdentityLift).continuedEqualLeviBruhatSummand hMin hP hQ r hA hT rho hsmooth hcalc φ
        hExp hMax hRho hφ w term D hD hTerm hReg
    exact ⟨c, π, k, v, a, T, hπ, hConj, hv, hAxis, hTopen, ha, fun hh => (hw hh).elim, hEq⟩

end Piece

/-- **On-axis form of the inducing part of the weak Eisenstein term.** The hypotheses and the
data are those of `EqualLeviEisensteinInducingPartStatement`, and the weak constant term with
its orthogonal remainder exists at every chart point `x`, not only on a dense open set. -/
def OnAxisEqualLeviEisensteinInducingPartStatement : Prop :=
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
    (P : StandardIndex F G fam.i fam.ν) (φ : AdelicGroupPoints F G → ℂ),
  P ≠ fam.top →
  IsSquareIntegrableInducedForm K hK.isCompact rho hsmooth hcalc (fam.p P) (fam.iU P) (fam.l P) φ →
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
  ∀ {n : ℕ} (full : (Fin n → ℝ) ≃ₗ[ℝ] RealCharacterParameter F (fam.P P)),
  ∃ (count : StandardIndex F G fam.i fam.ν → ℕ)
    (a : ∀ Q, Fin (count Q) → normalizerPoints fam.i)
    (c : ∀ Q, Fin (count Q) → (fam.M Q ⟶ fam.M P))
    (π : ∀ Q, Fin (count Q) → (fam.P Q ⟶ fam.M Q))
    (vectors : ∀ Q, Fin (count Q) → AdelicGroupPoints F G → ℂ)
    (coeff : ∀ Q, Fin (count Q) → (Fin n → ℂ) → ℂ)
    (U : Set (Fin n → ℂ)) (identity : Fin (count P)),
    IsOpen U ∧ range imaginarySlice ⊆ U ∧
    (∀ Q i, fam.l Q ≫ π Q i = 𝟙 (fam.M Q)) ∧
    (∀ Q i, IsWeylConjugation (fam.p P) (fam.l P) (fam.p Q) (fam.l Q) (a Q i).val (c Q i)) ∧
    (∀ Q i, schemeWeylCharacterAction fam.i (QuotientGroup.mk (a Q i) : relativeWeylGroup fam.i)⁻¹ ''
      Q.val = P.val) ∧
    (∀ Q i, IsSquareIntegrableInducedForm K hK.isCompact rho hsmooth hcalc
      (fam.p Q) (fam.iU Q) (fam.l Q) (vectors Q i)) ∧
    (∀ Q i, DifferentiableOn ℂ (coeff Q i) U) ∧
    (QuotientGroup.mk (a P identity) : relativeWeylGroup fam.i) = 1 ∧
    (∀ i : Fin (count P), (QuotientGroup.mk (a P i) : relativeWeylGroup fam.i) = 1 → i = identity) ∧
    vectors P identity = φ ∧ (∀ x, coeff P identity (imaginarySlice x) = 1) ∧
    ∀ x, ∀ Q, ∃ EQ : AdelicGroupPoints F G → ℂ,
      fam.IsWeakConstantTerm hsmooth (K.comap (ofInfinite F G).toMonoidHom) rho Q
        (E (realChart full (imaginarySlice x))) EQ ∧
      fam.IsSquareIntegrableOrthogonal K hK.isCompact rho hsmooth hcalc Q
        (EQ - ∑ i, coeff Q i (imaginarySlice x) •
          (fam.isIwasawaCompact_index hK Q).parameterTwist (vectors Q i)
            (weylParameter (fam.l P) (c Q i) (π Q i) (realChart full (imaginarySlice x))))

/-- The on-axis form gives the dense-set form, with the whole chart space as the dense set. -/
theorem equalLeviEisensteinInducingPart_of_onAxis
    (h : OnAxisEqualLeviEisensteinInducingPartStatement) :
    EqualLeviEisensteinInducingPartStatement := by
  intro F _ _ G _ _ _ fam K hK hMax hLevi hTorus N d rho hN hRho hsmooth hcalc P φ hP hφ
    r hi hW hF hA hT E D hD hE hReg n full
  obtain ⟨count, a, c, π, vectors, coeff, U, identity, hU, hAxisU, hπ, hConj, hMatch, hv, hCoeff,
    hId, hUnique, hVec, hCoeffId, hPart⟩ :=
    h F G fam K hK hMax hLevi hTorus rho hN hRho hsmooth hcalc P φ hP hφ r hi hW hF hA hT
      E D hD hE hReg full
  exact ⟨count, a, c, π, vectors, coeff, U, univ, identity, hU, hAxisU, isOpen_univ, dense_univ,
    hπ, hConj, hMatch, hv, hCoeff, hId, hUnique, hVec, hCoeffId, fun x _ => hPart x⟩

/-- The continued weak Bruhat formula, the finite equal-Levi intertwining expansion and the
on-axis orthogonality of the proper-target terms give the on-axis inducing part of the weak
constant term. -/
def OnAxisEqualLeviInducingPartFromBruhatStatement : Prop :=
  EisensteinWeakBruhatConstantTermStatement → IntertwiningSquareIntegrableExpansionStatement →
  OnAxisProperTargetBruhatOrthogonalityStatement → OnAxisEqualLeviEisensteinInducingPartStatement

set_option maxHeartbeats 2700000 in
set_option synthInstance.maxHeartbeats 600000 in
/-- The proof of `equalLeviInducingPartFromBruhat`, with the on-axis proper-target orthogonality
in place of its dense-set form. -/
theorem onAxisEqualLeviInducingPartFromBruhat : OnAxisEqualLeviInducingPartFromBruhatStatement := by
  classical
  intro hWeak hExp hProper F _ _ G _ _ _ fam K hK hMax hLevi hTorus N d rho hN hRho hsmooth hcalc
    P φ _ hφ r hi hw ht hA hT E D hD hE hReg n full
  let Idx := StandardIndex F G fam.i fam.ν
  let : Finite Idx := fam.finite_standardIndex
  let : Fintype Idx := Fintype.ofFinite _
  let hMin := fam.isIwasawaCompact_index hK (fam.indexOfSimpleRoots ∅)
  let b₀ (Q : Idx) := (fam.nonempty_standardBruhatConstantTermData P Q).some
  let b (Q : Idx) := (b₀ Q).withIdentityLift
  let Axis := range (imaginaryParameter F (fam.P P))
  let s (x : Fin n → ℝ) := realChart full (imaginarySlice x)
  have hs (x : Fin n → ℝ) : s x = imaginaryParameter F (fam.P P) (full x) := by
    change realChart full (imaginarySlice x) = _
    rw [show imaginarySlice x = (fun j => (x j : ℂ) * Complex.I) from funext fun _ => mul_comm _ _,
      realChart_I_mul]
  have hsAxis (x : Fin n → ℝ) : s x ∈ Axis := ⟨full x, (hs x).symm⟩
  choose term domains hAxis hTerms hRegular hAutomorphic hWeakTerm using fun Q : Idx =>
    hWeak F G fam P Q (b Q) K (fam.isIwasawaCompact_index hK P) hMin hMax hLevi rho hsmooth hRho
      φ hφ r hA hT E D hD hE hReg
  choose thresholds hChamber using hRegular
  choose c π k v a U hπ hConj hv hAxisU hU ha hIdentity hTermEq using
    fun (Q : Idx) (w : (b Q).EqualLeviIndex) =>
      equalLeviPieceFamily (b₀ Q) hK rho hsmooth hcalc r hA hT hExp hMax hRho hφ
        w (term Q w.val) (domains Q) (hAxis Q) (hTerms Q w.val) ⟨thresholds Q, fun t ht => hChamber Q t ht w.val⟩
  let Strict (Q : Idx) := {w : (b Q).FullSourceIndex // (b Q).targetIndex w.val ≠ Q}
  let : ∀ Q, Fintype (Strict Q) := fun _ => Fintype.ofFinite _
  have hStrict := fun (Q : Idx) (w : Strict Q) =>
    hProper F G fam K hK hMax hLevi hTorus rho hN hRho hsmooth hcalc P Q φ hφ (b Q) w.val
      ((b Q).targetIndex_lt_of_not_equal w.val w.property) r hi hw ht hA hT
      (term Q w.val) (domains Q) (hAxis Q) (hTerms Q w.val)
      ⟨thresholds Q, fun t ht => hChamber Q t ht w.val⟩ (fun x => (hAutomorphic Q x w.val).1)
  let Label (Q : Idx) := Σ w : (b Q).EqualLeviIndex, Fin (k Q w)
  let count (Q : Idx) := Fintype.card (Label Q)
  let encode (Q : Idx) : Label Q ≃ Fin (count Q) := Fintype.equivFin _
  let label (Q : Idx) (i : Fin (count Q)) := (encode Q).symm i
  let w₁ := (b P).identityIndex
  have hk₁ : k P w₁ = 1 := (hIdentity P w₁ rfl).1
  let i₁ : Fin (k P w₁) := ⟨0, by rw [hk₁]; exact Nat.zero_lt_one⟩
  let idLabel : Label P := ⟨w₁, i₁⟩
  let pt (Q : Idx) (i : Fin (count Q)) := (b Q).lift (label Q i).1.val.val
  let cv (Q : Idx) (i : Fin (count Q)) := c Q (label Q i).1
  let ret (Q : Idx) (i : Fin (count Q)) := π Q (label Q i).1
  let vectors (Q : Idx) (i : Fin (count Q)) := v Q (label Q i).1 (label Q i).2
  let coeff (Q : Idx) (i : Fin (count Q)) (z : Fin n → ℂ) :=
    a Q (label Q i).1 (label Q i).2 (realChart full z)
  let hol : Set (Fin n → ℂ) := ⋂ Q, ⋂ w : (b Q).EqualLeviIndex, (realChart full) ⁻¹' U Q w
  refine ⟨count, pt, cv, ret, vectors, coeff, hol, encode P idLabel,
    isOpen_iInter_of_finite (fun Q => isOpen_iInter_of_finite (fun w => (hU Q w n (realChart full)).1)),
    ?_,
    fun Q i => hπ Q (label Q i).1, fun Q i => hConj Q (label Q i).1,
    ?_, fun Q i => hv Q (label Q i).1 (label Q i).2, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro _ ⟨x, rfl⟩
    exact mem_iInter.mpr fun Q => mem_iInter.mpr fun w => hAxisU Q w (hsAxis x)
  · intro Q i
    let w := (label Q i).1
    change schemeWeylCharacterAction fam.i (QuotientGroup.mk ((b Q).lift w.val.val) :
      relativeWeylGroup fam.i)⁻¹ '' Q.val = P.val
    rw [(b Q).lift_spec]
    exact ((b Q).fullEndpoints_iff w.val.val).mp ⟨w.val.property, w.property⟩
  · intro Q i
    let w := (label Q i).1
    refine (isHolomorphicOn_iff_differentiableOn_scalar.mp ((ha Q w (label Q i).2).2 n
      (realChart full)).2.2.1).mono ?_
    exact fun z hz => mem_iInter.mp (mem_iInter.mp hz Q) w
  · change (QuotientGroup.mk ((b P).lift (label P (encode P idLabel)).1.val.val) :
      relativeWeylGroup fam.i) = 1
    rw [(b P).lift_spec]
    simp only [label, Equiv.symm_apply_apply, idLabel, w₁, StandardBruhatConstantTermData.identityIndex_val]
  · intro i hi
    have hClass : (label P i).1.val.val.val = 1 := by
      change (QuotientGroup.mk ((b P).lift (label P i).1.val.val) : relativeWeylGroup fam.i) = 1 at hi
      rwa [(b P).lift_spec] at hi
    have he : (label P i).1 = w₁ := (b P).eq_identityIndex (label P i).1 hClass
    apply (encode P).symm.injective
    simp only [Equiv.symm_apply_apply]
    change label P i = idLabel
    generalize label P i = l at he ⊢
    obtain ⟨w, j⟩ := l
    change w = w₁ at he
    subst w
    have hj : j = i₁ := Fin.ext (by have hj := j.isLt; have hi := i₁.isLt; omega)
    exact congrArg (fun j => (⟨w₁, j⟩ : Label P)) hj
  · exact (congrArg (fun l : Label P => v P l.1 l.2)
      ((encode P).symm_apply_apply idLabel)).trans ((hIdentity P w₁ rfl).2 i₁).1
  · intro x
    exact (congrArg (fun l : Label P => a P l.1 l.2 (s x))
      ((encode P).symm_apply_apply idLabel)).trans (((hIdentity P w₁ rfl).2 i₁).2 (s x))
  · intro x Q
    let lam₀ := s x
    let p := fun w : (b Q).FullSourceIndex => (b Q).targetIndex w.val = Q
    let retained : (AdelicGroupPoints F G → ℂ) := ∑ w : (b Q).EqualLeviIndex, term Q w.val lam₀
    let remainder : (AdelicGroupPoints F G → ℂ) := ∑ w : Strict Q, term Q w.val lam₀
    have hSum : (∑ w : (b Q).FullSourceIndex, term Q w lam₀) = retained + remainder := by
      let e : (b Q).EqualLeviIndex ⊕ Strict Q ≃ (b Q).FullSourceIndex := Equiv.sumCompl p
      rw [← e.sum_comp (fun w => term Q w lam₀), Fintype.sum_sum_type]
      rfl
    have hRetained : retained = ∑ i, coeff Q i (imaginarySlice x) •
        (fam.isIwasawaCompact_index hK Q).parameterTwist (vectors Q i)
          (weylParameter (fam.l P) (cv Q i) (ret Q i) lam₀) := by
      rw [← (encode Q).sum_comp, Fintype.sum_sigma]
      refine Finset.sum_congr rfl fun w _ => (hTermEq Q w lam₀ (hsAxis x)).trans ?_
      refine Finset.sum_congr rfl fun j _ => ?_
      exact (congrArg (fun l : Label Q => a Q l.1 l.2 lam₀ •
        (fam.isIwasawaCompact_index hK Q).parameterTwist (v Q l.1 l.2)
          (weylParameter (fam.l P) (c Q l.1) (π Q l.1) lam₀))
        ((encode Q).symm_apply_apply ⟨w, j⟩)).symm
    refine ⟨∑ w, term Q w lam₀, ?_, ?_⟩
    · change fam.IsWeakConstantTerm hsmooth (K.comap (ofInfinite F G).toMonoidHom) rho Q
        (E (s x)) (∑ w, term Q w (s x))
      rw [hs x]
      exact hWeakTerm Q (full x)
    · change fam.IsSquareIntegrableOrthogonal K hK.isCompact rho hsmooth hcalc Q
        ((∑ w : (b Q).FullSourceIndex, term Q w lam₀) - _)
      rw [hSum, ← hRetained, add_sub_cancel_left]
      exact (fam.squareIntegrableOrthogonalSubmodule Q hK.isCompact rho hsmooth hcalc).sum_mem
        (fun w _ => by rw [show lam₀ = imaginaryParameter F (fam.P P) (full x) from hs x]; exact hStrict Q w (full x))

end Langlands.Global
