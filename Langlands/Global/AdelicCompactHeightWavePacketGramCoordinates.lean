import Langlands.Global.AdelicCompactHeightWavePacketGram

/-! # The norm-one pairing of compact-height cusp packets, with its height coordinates

The Gram identity of `exists_integral_compactHeightWavePacketGram`, stated together with the
duality between the chosen spectral coordinates and the relative split coordinates. -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj ComplexConjugate NNReal

set_option autoImplicit false

namespace Langlands.Global

open GroupScheme AdelicGroupPoints RepresentationGrowth Automorphic.GroupSchemeFunctions
  PositiveRealTorus ParabolicIwasawaMeasure RealTorusSpace Langlands.Group.RelativeWeylIndexing
  Langlands.Analysis


namespace StandardParabolicFamily

variable {F : Type} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  (fam : StandardParabolicFamily F G) (I J : StandardIndex F G fam.i fam.ν)
  {K : Subgroup (AdelicGroupPoints F G)}

attribute [local instance] StandardParabolicFamily.isClosedImmersion_p

local notation "A" => AdelicGroupPoints F G
local notation "P" => fam.P J
local notation "M" => fam.M J
local notation "p" => fam.p J
local notation "l" => fam.l J
local notation "leviMap" => map F M G (l ≫ p)
local notation "Kinf" => K.comap (ContinuousMonoidHom.toMonoidHom (ofInfinite F G))
local notation "B" => relativePositiveSubgroup (l ≫ p) (fam.a J)
local notation "rel" => fam.relativeSplitPoint J
local notation "relP" => fam.relativeParabolicSplitPoint J
local notation "U" => SubgroupFunctor.range (fam.iU J ≫ p)
local notation "AU" => AdelicSubgroupPoints.adelicPoints F G U
local notation "ΓN" => AdelicSubgroupPoints.rationalSubgroup F G U
local notation "ΓM" => rationalNormOneSubgroup F M
local notation "νU" => Measure.restrict (AdelicSubgroupPoints.normalizedHaarMeasure F G U)
  (LeftCosetSpace.fundamentalDomain ΓN (AdelicSubgroupPoints.isDiscrete_rationalSubgroup F G U))
local notation "νM" => Measure.restrict (Measure.haar : Measure (normOneSubgroup F M))
  (LeftCosetSpace.fundamentalDomain ΓM (isDiscrete_rationalNormOneSubgroup F M))

local instance compactHeightGramCoordinatesRadicalClosed : IsClosed (AU : Set A) :=
  AdelicSubgroupPoints.isClosed_adelicPoints_range F G (fam.iU J ≫ p)

/-- The linear map `eJ` into the real character parameters of `P` and the coordinate map `xJ` on
the relative positive split subgroup are dual: the real pairing of `eJ u` with the logarithmic
height of `b` is the Euclidean inner product of `u` with `xJ b`. -/
def IsRelativeSplitDual {nJ : ℕ} (eJ : (Fin nJ → ℝ) →ₗ[ℝ] RealCharacterParameter F P)
    (xJ : B → EuclideanSpace ℝ (Fin nJ)) : Prop :=
  ∀ b u, realParameterPairing F P (eJ u) (characterLog F P (relP b)) =
    inner ℝ (WithLp.toLp 2 u : EuclideanSpace ℝ (Fin nJ)) (xJ b)

/-- Spectral coordinates dual to a surjective coordinate map on the relative split group fill
the relative parameter space: every relative parameter is `eJ u` for some `u`. -/
theorem exists_eq_of_relativeSplitDual {nJ : ℕ} (rJ : Fin nJ ≃ fam.relativeSimpleRoots J)
    (eJ : (Fin nJ → ℝ) →ₗ[ℝ] RealCharacterParameter F P) (xJ : B → EuclideanSpace ℝ (Fin nJ))
    (hxJ : Function.Surjective xJ) (hRel : ∀ u, eJ u ∈ relativeParameterSpace (F := F) p)
    (hDual : fam.IsRelativeSplitDual J eJ xJ)
    (mu : RealCharacterParameter F P) (hmu : mu ∈ relativeParameterSpace (F := F) p) :
    ∃ u, eJ u = mu := by
  obtain ⟨E, -⟩ := fam.relativeSpectralCorootChart J
  let Vrel := relativeParameterSpace (F := F) p
  let e' : (Fin nJ → ℝ) →ₗ[ℝ] Vrel := LinearMap.codRestrict Vrel eJ hRel
  have : FiniteDimensional ℝ Vrel := LinearEquiv.finiteDimensional E
  have hinj : Function.Injective e' := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro u hu
    have h0 : eJ u = 0 := congrArg Subtype.val hu
    obtain ⟨b, hb⟩ := hxJ (WithLp.toLp 2 u)
    have h1 := hDual b u
    rw [h0, map_zero, LinearMap.zero_apply, hb] at h1
    have h2 : (WithLp.toLp 2 u : EuclideanSpace ℝ (Fin nJ)) = 0 :=
      inner_self_eq_zero.mp h1.symm
    exact (WithLp.toLp_eq_zero 2).mp h2
  have hrank : Module.finrank ℝ (Fin nJ → ℝ) = Module.finrank ℝ Vrel := by
    rw [← LinearEquiv.finrank_eq E, Module.finrank_fin_fun, Module.finrank_fintype_fun_eq_card,
      Fintype.card_congr rJ.symm, Fintype.card_fin]
  have hsurj : Function.Surjective e' :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hrank).mp hinj
  obtain ⟨u, hu⟩ := hsurj ⟨mu, hmu⟩
  exact ⟨u, congrArg Subtype.val hu⟩

set_option maxHeartbeats 4200000 in
/-- Two compact-height wave packets of cuspidal inducing functions are
absolutely pairable on the norm-one rational quotient. On sufficiently
regular contours the pairing is a Weyl sum of actual intertwining
pairings with Fourier–Laplace coefficients. The split measure
normalization is a positive scalar, independent of both profiles. -/
theorem exists_integral_compactHeightWavePacketGram_coroot
    [Fintype (relativeWeylGroup fam.i)]
    [∀ Q, Mono (CommGroupScheme.groupHom (fam.f Q)).hom.hom.left]
    (hK : IsIwasawaCompact (fam.p fam.bot) K) (hKmax : IsMaximalCompactSubgroup F G K)
    (hKlevi : ∀ Q : StandardIndex F G fam.i fam.ν, IsMaximalCompactSubgroup F (fam.M Q)
      (K.comap (map F (fam.M Q) G (fam.l Q ≫ fam.p Q)).toMonoidHom))
    {N d : ℕ} (rho : MatrixRepresentation G (Fin N)) (hN : 0 < N)
    (hsmooth : SmoothOfRelativeDimension d G.X.hom) (hρ : IsClosedSubgroup rho)
    (φ ψ : A → ℂ)
    (hφ : fam.IsAutomorphicOn hsmooth Kinf rho I φ) (hψ : fam.IsAutomorphicOn hsmooth Kinf rho J ψ)
    (hφcusp : fam.IsCuspidalAlong I φ) (hψcusp : fam.IsCuspidalAlong J ψ)
    (hφsplit : IsSplitComponentEquivariant (fam.p I) (fam.l I) φ)
    (hψsplit : IsSplitComponentEquivariant p l ψ)
    {nI nJ : ℕ} (eI : (Fin nI → ℝ) →ₗ[ℝ] RealCharacterParameter F (fam.P I))
    (rJ : Fin nJ ≃ fam.relativeSimpleRoots J) :
    ∃ (eJ : (Fin nJ → ℝ) →ₗ[ℝ] RealCharacterParameter F P)
      (xJ : B ≃ₜ EuclideanSpace ℝ (Fin nJ)) (m : ℕ) (n : Fin m → normalizerPoints fam.i)
      (c : Fin m → (fam.M J ⟶ fam.M I)) (ret : Fin m → (P ⟶ M))
      (RI RJ : ℝ) (cJ : ℝ≥0),
      (∀ u, eJ u ∈ relativeParameterSpace (F := F) p) ∧
      fam.IsRelativeSplitDual J eJ xJ ∧
      fam.IsCorootCoordinateMap J rJ eJ ∧
      (∃ e : Fin m ≃ fam.LeviMatchingWeylIndex I J,
        ∀ w, (e w).val = (QuotientGroup.mk (n w) : relativeWeylGroup fam.i)) ∧
      (∀ w, IsWeylConjugation (fam.p I) (fam.l I) p l (n w).val (c w)) ∧
      (∀ w, l ≫ ret w = 𝟙 M) ∧ 0 < cJ ∧
      ∀ (σI : Fin nI → ℝ) (σJ : Fin nJ → ℝ),
        let sI := realToComplexParameter (fam.P I) (eI σI)
        let sJ := realToComplexParameter P (eJ σJ)
        (fam.rootPresentation I).IsRegularParameter
          (fam.isCompatible I).splitComponent.isCentralSplitTorus.1.1
          fam.maximalSplit.isSplitSubtorus.1 RI sI →
        (fam.rootPresentation J).IsRegularParameter
          (fam.isCompatible J).splitComponent.isCentralSplitTorus.1.1
          fam.maximalSplit.isSplitSubtorus.1 RJ sJ →
        ∀ {fI : EuclideanSpace ℝ (Fin nI) → ℂ} {fJ : EuclideanSpace ℝ (Fin nJ) → ℂ},
          ContDiff ℝ (⊤ : ℕ∞) fI → HasCompactSupport fI →
          ContDiff ℝ (⊤ : ℕ∞) fJ → HasCompactSupport fJ →
          let hI := fam.isIwasawaCompact_of_minimal hK I
          let hJ := fam.isIwasawaCompact_of_minimal hK J
          let lam (t : Fin nI → ℝ) := sI + imaginaryParameter F (fam.P I) (((2 * Real.pi) • eI) t)
          let ν := fun w t => weylParameter (fam.l I) (c w) (ret w) (lam t)
          let op := fun w t => hI.intertwiningOperator hJ (fam.iU I) (fam.l I) (fam.iU J)
            (c w) (ret w) (n w).val φ (lam t)
          let pair (q : NormOneRationalQuotient F G) := hJ.compactHeightWavePacket ψ eJ σJ fJ q.out.val *
            conj (hI.compactHeightWavePacket φ eI σI fI q.out.val)
          Integrable pair (normOneRationalQuotientHaarMeasure F G) ∧
            (∫ q, pair q ∂normOneRationalQuotientHaarMeasure F G) =
              ∫ k, ∑ w, ∫ t, conj (compactHeightSpectralCoefficient fI σI t) *
                (((cJ : ℂ) * compactHeightLaplace fJ (fun j =>
                    -conj (complexParameterPairing F P (ν w t) (fam.relativeCoroot J (rJ j))))) *
                  conj (fam.inducingLeviPairingAt J (op w t) ψ k.val)) ∂volume
                ∂(compactHaarProbability F G K hK.isCompact) := by
  classical
  let : Mono fam.i.hom.hom.left := fam.maximalSplit.isSplitSubtorus.mono
  let : IsFiniteMeasure νU := (fam.finiteMeasure_radicalLeviFundamentalDomains J).1
  let : IsFiniteMeasure νM := (fam.finiteMeasure_radicalLeviFundamentalDomains J).2
  let hI := fam.isIwasawaCompact_of_minimal hK I
  let hJ := fam.isIwasawaCompact_of_minimal hK J
  obtain ⟨m, n, c, ret, RW, da, hIndex, hw, hRet, hHaar, hsf, hGram⟩ :=
    fam.exists_integral_cuspidalWeylPacketPairing I J hK hKmax hKlevi rho hsmooth hρ φ hφ hφcusp hφsplit
  obtain ⟨eJ, xJ, hRel, hDual, hCoroot, hTransform⟩ := fam.exists_relativeSplitHeightTransform_coroot J rJ
  obtain ⟨cJ, hcJ, hTransform⟩ := hTransform da hHaar
  let : da.IsHaarMeasure := hHaar
  let : SigmaFinite da := hsf
  obtain ⟨R₀, hR₀⟩ := fam.exists_shiftedEisensteinMajorants I hI rho hN hρ hφ.1 hφ.2.2.2.2
  obtain ⟨RJ, hRJ⟩ := fam.exists_shiftedEisensteinMajorants J hJ rho hN hρ hψ.1 hψ.2.2.2.2
  obtain ⟨R₁, hR₁⟩ := fam.exists_shiftedIntertwiningIntegral_bounds (n := nI) I J hI rho hN hρ
    hφ.2.1.1 hφ.1 hφ.2.2.2.2
  refine ⟨eJ, xJ, m, n, c, ret, max R₀ (max RW R₁), RJ, cJ, hRel, hDual, hCoroot, hIndex, hw, hRet, hcJ, ?_⟩
  intro σI σJ sI sJ hσI hσJ fI fJ hfI hsI hfJ hsJ hi hj lam ν op pair
  let eI' := (2 * Real.pi) • eI
  let eJ' := (2 * Real.pi) • eJ
  let aI := compactHeightSpectralCoefficient fI σI
  let aJ := compactHeightSpectralCoefficient fJ σJ
  let f := hJ.mellinWeightedSection ψ sJ eJ' volume aJ
  let profile := fJ ∘ xJ
  obtain ⟨hmajI, BI, dI, hBI, hdI, hGrowth⟩ := hR₀ sI (ParabolicRootPresentation.IsRegularParameter.mono _ _ _ (le_max_left _ _) hσI)
  obtain ⟨hmajJ, _⟩ := hRJ sJ hσJ
  obtain ⟨haI, _⟩ := hI.mellinWeightedSection_compactHeight φ eI σI hfI hsI
  obtain ⟨haJ, hInv⟩ := hJ.mellinWeightedSection_compactHeight ψ eJ σJ hfJ hsJ
  obtain ⟨_, _, _, EI, VI, hEI, hEcm, hVI, _⟩ :=
    fam.exists_convergentShiftedPacket_periodization I hI φ hφ.2.1.1 hφ.1 sI eI' volume aI haI hmajI
  obtain ⟨hfc, hf, hfU, EJ, VJ, hEJ, _, hVJ, hperJ⟩ :=
    fam.exists_convergentShiftedPacket_periodization J hJ ψ hψ.2.1.1 hψ.1 sJ eJ' volume aJ haJ hmajJ
  have hWI : evaluate F G VI = hI.compactHeightWavePacket φ eI σI fI := by
    funext g
    rw [hVI]
    simp_rw [hEI]
    rfl
  have hWJ : evaluate F G VJ = hJ.compactHeightWavePacket ψ eJ σJ fJ := by
    funext g
    rw [hVJ]
    simp_rw [hEJ]
    rfl
  have hReg t : (fam.rootPresentation I).IsRegularParameter
      (fam.isCompatible I).splitComponent.isCentralSplitTorus.1.1
      fam.maximalSplit.isSplitSubtorus.1 RW (lam t) :=
    (EisensteinLine.isRegularParameter_add_imaginaryParameter (fam.rootPresentation I)
      (fam.isCompatible I).splitComponent.isCentralSplitTorus.1.1
      fam.maximalSplit.isSplitSubtorus.1 sI (eI' t)).mpr
      (ParabolicRootPresentation.IsRegularParameter.mono _ _ _
        ((le_max_left RW R₁).trans (le_max_right _ _)) hσI)
  have hProfile : Continuous profile := hfJ.continuous.comp xJ.continuous
  have hCompact : HasCompactSupport profile := hsJ.comp_homeomorph xJ
  have hSlice (m₀ : normOneSubgroup F M) (b : B) (k : K) :
      f (leviMap m₀.val * (rel b * k.val)) =
        ψ (leviMap m₀.val * (rel b * k.val)) * profile b := by
    have h1 := hInv (leviMap m₀.val * (rel b * k.val))
    rw [fam.mellinHeightCoordinates_relativeSplitSlice J hJ eJ xJ hDual m₀ b k] at h1
    exact h1
  have hCusp (b : B) (k : K) := fam.isLeviCuspForm_inducingSplitCompactSlice J hKmax
    rho hsmooth hρ hψ hψcusp hψsplit b k
  have hDecay := fam.exists_uniformWeightedBound_of_cuspidalCompactSlices J hKmax (hKlevi J)
    rho hN hsmooth ψ hψ (fun k => fam.isLeviCuspForm_inducingCompactSlice J hKmax rho hsmooth hρ hψ hψcusp k)
  let H := adelicHeight F G rho
  let A₀ := ∫ t, ‖aI t‖
  have hA₀ : 0 ≤ A₀ := integral_nonneg fun _ => norm_nonneg _
  have hVIBound (g : A) : ‖evaluate F G VI g‖ ≤ (A₀ * BI) * H g ^ dI := by
    rw [hVI]
    calc
      _ ≤ ∫ t, ‖aI t‖ * (BI * H g ^ dI) :=
        norm_integral_le_of_norm_le (haI.norm.mul_const _) (Filter.Eventually.of_forall fun t => by
          rw [norm_mul, hEI t]
          exact mul_le_mul_of_nonneg_left (hGrowth (eI' t) g) (norm_nonneg _))
      _ = _ := by rw [integral_mul_const, mul_assoc]
  obtain ⟨D, hD, hDrep⟩ := hDecay dI
  have hPar := fam.integrable_parabolicQuotient_compactSplitProfile J hK rho hN VI
    (mul_nonneg hA₀ hBI) hdI hVIBound f ψ profile hProfile hCompact hfc.measurable hf hfU hψsplit
    hSlice (hDecay dI)
  have hJoint (b : B) (k : K) :
      Integrable (fam.constantTermLeviTestKernel J EI aI (rel b * k.val)
        (fam.parabolicLeviTestSection J f b k)) (Measure.prod νM (Measure.prod νU volume)) := by
    let test := fam.parabolicLeviTestSection J f b k
    have htm : Measurable test := (hfc.comp ((leviMap).continuous.mul_const _)).measurable
    have hti : IsLeftInvariantUnder F M (rationalSubgroup F M) test := by
      rintro _ ⟨r, rfl⟩ g
      exact fam.parabolicLeviTestSection_invariant J f hf b k r g
    have htw : fam.HasWeightedLeviTestBound J rho test := by
      intro d₀ hd₀
      obtain ⟨D₀, hD₀, hD₀rep⟩ := hDecay d₀
      let a := ‖fam.halfModulus J (relP b) * profile b‖
      refine ⟨a * D₀, mul_nonneg (norm_nonneg _) hD₀, fun q => ?_⟩
      obtain ⟨m₀, hm₀, hbnd⟩ := hD₀rep q
      refine ⟨m₀, hm₀, ?_⟩
      have htest : test m₀.val =
          ψ (leviMap m₀.val * k.val) * (fam.halfModulus J (relP b) * profile b) := by
        unfold test parabolicLeviTestSection
        rw [hSlice, fam.splitComponentEquivariant_relativeLeviSlice J hψsplit]
        ring
      rw [htest, norm_mul]
      calc
        _ = a * (‖ψ (leviMap m₀.val * k.val)‖ * H (leviMap m₀.val) ^ d₀) := by unfold a; ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (hbnd k) (norm_nonneg _)
    exact fam.integrable_constantTermLeviTestKernel_of_weighted J rho volume hN EI aI haI hEcm.measurable
      test htm hti htw (rel b * k.val) hBI hdI fun t g => by rw [hEI t]; exact hGrowth (eI' t) g
  have hSplit (w : Fin m) :=
    hR₁ sI (ParabolicRootPresentation.IsRegularParameter.mono _ _ _
      ((le_max_right RW R₁).trans (le_max_right _ _)) hσI) (n w).val (c w) (hw w) eI'
  have hIntegrableWeyl (k : K) (w : Fin m) :
      Integrable (fun z : B × (Fin nI → ℝ) => conj (aI z.2 *
        fam.leviPairing J (hJ.parameterTwist (op w z.2) (ν w z.2)) (rel z.1 * k.val)
          (fun v => ψ (leviMap v * (rel z.1 * k.val)) * profile z.1)))
        ((da.withDensity (relativePositiveDensity p l (fam.a J))).prod volume) := by
    obtain ⟨hTc, hTi, C, e, hC, he, hT⟩ := hSplit w
    let T := fun t => hI.intertwiningIntegral (fam.iU I) (fam.iU J ≫ p) (n w).val φ (lam t)
    have hψi : IsLeftInvariantUnder F G (rationalImage F (l ≫ p)) ψ :=
      fun z hz => hψ.1 z (Subgroup.mem_sup_right hz)
    have hψw : fam.HasWeightedLeviTestBound J rho (fun m => ψ (leviMap m * k.val)) := by
      intro d₀ hd₀
      obtain ⟨C₀, hC₀, hD₀⟩ := hDecay d₀
      refine ⟨C₀, hC₀, fun q => ?_⟩
      obtain ⟨m₀, hm₀, hbound⟩ := hD₀ q
      refine ⟨m₀, hm₀, ?_⟩
      rw [mul_comm]
      exact hbound k
    have hwTwist (t : Fin nI → ℝ) : hJ.parameterTwist (op w t) (ν w t) = T t := by
      funext g
      exact hI.parameterTwist_intertwiningOperator hJ (fam.iU I) (fam.l I) (fam.iU J)
        (c w) (ret w) (n w).val φ (lam t) g
    simp_rw [hwTwist]
    exact fam.integrable_spectralLeviPairing_compactSplitProfile J volume da rho hN T hTc.measurable
      hTi hC he hT aI haI ψ hψ.2.1.1 hψsplit hψi k hψw profile hProfile hCompact
  have hFEquiv : (fun q : NormOneRationalQuotient F G =>
      parabolicRationalPeriodization p f q.out.val * conj (evaluate F G VI q.out.val)) = pair := by
    funext q
    rw [← hperJ, hWI, hWJ]
  have hL (lam' : ComplexCharacterParameter F P) :
      (∫ b, profile b * conj (parameterPower F P lam' (relP b)) ∂da) =
        (cJ : ℂ) * compactHeightLaplace fJ (fun j =>
          -conj (complexParameterPairing F P lam' (fam.relativeCoroot J (rJ j)))) :=
    hTransform fJ lam'
  have h := hGram volume lam hReg EI VI aI f ψ profile hEI hVI hfc.measurable hf hfU hψsplit
    hCusp (fun b k m => hSlice m b k) hPar hJoint hIntegrableWeyl
  simp only [hL] at h
  rw [hFEquiv] at h
  exact h

/-- The Gram formula retaining only the duality description of the target chart. -/
theorem exists_integral_compactHeightWavePacketGram_coordinates
    [Fintype (relativeWeylGroup fam.i)]
    [∀ Q, Mono (CommGroupScheme.groupHom (fam.f Q)).hom.hom.left]
    (hK : IsIwasawaCompact (fam.p fam.bot) K) (hKmax : IsMaximalCompactSubgroup F G K)
    (hKlevi : ∀ Q : StandardIndex F G fam.i fam.ν, IsMaximalCompactSubgroup F (fam.M Q)
      (K.comap (map F (fam.M Q) G (fam.l Q ≫ fam.p Q)).toMonoidHom))
    {N d : ℕ} (rho : MatrixRepresentation G (Fin N)) (hN : 0 < N)
    (hsmooth : SmoothOfRelativeDimension d G.X.hom) (hρ : IsClosedSubgroup rho)
    (φ ψ : A → ℂ)
    (hφ : fam.IsAutomorphicOn hsmooth Kinf rho I φ) (hψ : fam.IsAutomorphicOn hsmooth Kinf rho J ψ)
    (hφcusp : fam.IsCuspidalAlong I φ) (hψcusp : fam.IsCuspidalAlong J ψ)
    (hφsplit : IsSplitComponentEquivariant (fam.p I) (fam.l I) φ)
    (hψsplit : IsSplitComponentEquivariant p l ψ)
    {nI nJ : ℕ} (eI : (Fin nI → ℝ) →ₗ[ℝ] RealCharacterParameter F (fam.P I))
    (rJ : Fin nJ ≃ fam.relativeSimpleRoots J) :
    ∃ (eJ : (Fin nJ → ℝ) →ₗ[ℝ] RealCharacterParameter F P)
      (xJ : B ≃ₜ EuclideanSpace ℝ (Fin nJ)) (m : ℕ) (n : Fin m → normalizerPoints fam.i)
      (c : Fin m → (fam.M J ⟶ fam.M I)) (ret : Fin m → (P ⟶ M))
      (RI RJ : ℝ) (cJ : ℝ≥0),
      (∀ u, eJ u ∈ relativeParameterSpace (F := F) p) ∧
      fam.IsRelativeSplitDual J eJ xJ ∧
      (∃ e : Fin m ≃ fam.LeviMatchingWeylIndex I J,
        ∀ w, (e w).val = (QuotientGroup.mk (n w) : relativeWeylGroup fam.i)) ∧
      (∀ w, IsWeylConjugation (fam.p I) (fam.l I) p l (n w).val (c w)) ∧
      (∀ w, l ≫ ret w = 𝟙 M) ∧ 0 < cJ ∧
      ∀ (σI : Fin nI → ℝ) (σJ : Fin nJ → ℝ),
        let sI := realToComplexParameter (fam.P I) (eI σI)
        let sJ := realToComplexParameter P (eJ σJ)
        (fam.rootPresentation I).IsRegularParameter
          (fam.isCompatible I).splitComponent.isCentralSplitTorus.1.1
          fam.maximalSplit.isSplitSubtorus.1 RI sI →
        (fam.rootPresentation J).IsRegularParameter
          (fam.isCompatible J).splitComponent.isCentralSplitTorus.1.1
          fam.maximalSplit.isSplitSubtorus.1 RJ sJ →
        ∀ {fI : EuclideanSpace ℝ (Fin nI) → ℂ} {fJ : EuclideanSpace ℝ (Fin nJ) → ℂ},
          ContDiff ℝ (⊤ : ℕ∞) fI → HasCompactSupport fI →
          ContDiff ℝ (⊤ : ℕ∞) fJ → HasCompactSupport fJ →
          let hI := fam.isIwasawaCompact_of_minimal hK I
          let hJ := fam.isIwasawaCompact_of_minimal hK J
          let lam (t : Fin nI → ℝ) := sI + imaginaryParameter F (fam.P I) (((2 * Real.pi) • eI) t)
          let ν := fun w t => weylParameter (fam.l I) (c w) (ret w) (lam t)
          let op := fun w t => hI.intertwiningOperator hJ (fam.iU I) (fam.l I) (fam.iU J)
            (c w) (ret w) (n w).val φ (lam t)
          let pair (q : NormOneRationalQuotient F G) := hJ.compactHeightWavePacket ψ eJ σJ fJ q.out.val *
            conj (hI.compactHeightWavePacket φ eI σI fI q.out.val)
          Integrable pair (normOneRationalQuotientHaarMeasure F G) ∧
            (∫ q, pair q ∂normOneRationalQuotientHaarMeasure F G) =
              ∫ k, ∑ w, ∫ t, conj (compactHeightSpectralCoefficient fI σI t) *
                (((cJ : ℂ) * compactHeightLaplace fJ (fun j =>
                    -conj (complexParameterPairing F P (ν w t) (fam.relativeCoroot J (rJ j))))) *
                  conj (fam.inducingLeviPairingAt J (op w t) ψ k.val)) ∂volume
                ∂(compactHaarProbability F G K hK.isCompact) := by
  obtain ⟨e, x, m, w, c, ret, RI, RJ, scale, hrel, hdual, _, h⟩ :=
    fam.exists_integral_compactHeightWavePacketGram_coroot I J hK hKmax hKlevi rho hN hsmooth hρ
      φ ψ hφ hψ hφcusp hψcusp hφsplit hψsplit eI rJ
  exact ⟨e, x, m, w, c, ret, RI, RJ, scale, hrel, hdual, h⟩

end StandardParabolicFamily

end Langlands.Global
