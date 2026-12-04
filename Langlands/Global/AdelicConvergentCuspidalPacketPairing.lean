import Langlands.Global.AdelicParabolicQuotientLeviPairing
import Langlands.Global.AdelicCuspidalWeylPairingHeights
import Langlands.Global.AdelicSplitProfileLeviPairing
import Langlands.Global.AdelicIntertwiningLeviHaarBalance
import Langlands.Global.AdelicIntertwiningNormalizedLevi

/-! # The Weyl pairing of a cuspidal packet in the chamber of convergence -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj ComplexConjugate

set_option autoImplicit false

namespace Langlands.Global.StandardParabolicFamily

open GroupScheme AdelicGroupPoints PositiveRealTorus ParabolicIwasawaMeasure
  Automorphic.GroupSchemeFunctions RealTorusSpace Langlands.Group.RelativeWeylIndexing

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
local notation "a" => fam.a J
local notation "leviMap" => map F M G (l ≫ p)
local notation "B" => relativePositiveSubgroup (l ≫ p) a
local notation "rel" => fam.relativeSplitPoint J
local notation "relP" => fam.relativeParabolicSplitPoint J
local notation "QP" => LeftCosetSpace (parabolicRationalNormOneSubgroup p)
local notation "dP" => LeftCosetSpace.haarQuotientMeasure (parabolicRationalNormOneSubgroup p)
  (isDiscrete_parabolicRationalNormOneSubgroup p)
local notation "AU" => AdelicSubgroupPoints.adelicPoints F G (SubgroupFunctor.range (fam.iU J ≫ p))
local notation "ΓU" => AdelicSubgroupPoints.rationalSubgroup F G (SubgroupFunctor.range (fam.iU J ≫ p))
local notation "νU" => Measure.restrict (AdelicSubgroupPoints.normalizedHaarMeasure F G
  (SubgroupFunctor.range (fam.iU J ≫ p))) (LeftCosetSpace.fundamentalDomain ΓU
  (AdelicSubgroupPoints.isDiscrete_rationalSubgroup F G (SubgroupFunctor.range (fam.iU J ≫ p))))
local notation "ΓM" => rationalNormOneSubgroup F M
local notation "νM" => Measure.restrict (Measure.haar : Measure (normOneSubgroup F M))
  (LeftCosetSpace.fundamentalDomain ΓM (isDiscrete_rationalNormOneSubgroup F M))
local notation "dB" => fun da : Measure B => Measure.withDensity da (relativePositiveDensity p l a)
local notation "QG" => NormOneRationalQuotient F G
local notation "dG" => normOneRationalQuotientHaarMeasure F G
local notation "dK" => fun hKc : IsCompact (K : Set A) => compactHaarProbability F G K hKc
local notation "gBK" => fun (b : B) (k : K) => rel b * (k : A)
local notation "ψBK" => fun (ψ : A → ℂ) (b : B) (k : K) =>
  fun m : AdelicGroupPoints F M => ψ (leviMap m * gBK b k)

local instance : IsClosed (AU : Set A) :=
  AdelicSubgroupPoints.isClosed_adelicPoints_range F G (fam.iU J ≫ p)

private theorem leviPairing_mul_test (f : A → ℂ) (g : A)
    {ψ₁ ψ₂ : AdelicGroupPoints F M → ℂ} {c : ℂ}
    (h : ∀ m : normOneSubgroup F M, ψ₁ m.val = ψ₂ m.val * c) :
    fam.leviPairing J f g ψ₁ = fam.leviPairing J f g ψ₂ * conj c := by
  unfold leviPairing
  rw [← integral_mul_const]
  apply integral_congr_ae (Filter.Eventually.of_forall fun q => ?_)
  simp only [leviPairingIntegrand, h, map_mul, mul_assoc]

private theorem integral_conj_integral_sum {X Y Idx : Type*}
    [MeasurableSpace X] [MeasurableSpace Y] [Fintype Idx]
    (da : Measure Y) [SFinite da] (dτ : Measure X) [SFinite dτ]
    (c : X → ℂ) (L : Idx → Y → X → ℂ)
    (h : ∀ i, Integrable (fun z : Y × X => conj (c z.2 * L i z.1 z.2)) (da.prod dτ)) :
    (∫ y, conj (∫ t, c t * ∑ i, L i y t ∂dτ) ∂da) =
      ∑ i, ∫ y, conj (∫ t, c t * L i y t ∂dτ) ∂da := by
  simp only [← integral_conj, Finset.mul_sum, map_sum]
  calc
    _ = ∫ y, ∑ i, ∫ t, conj (c t * L i y t) ∂dτ ∂da := by
      apply integral_congr_ae
      filter_upwards [ae_all_iff.2 (fun i => (h i).prod_right_ae)] with y hy
      exact integral_finsetSum _ fun i _ => hy i
    _ = _ := integral_finsetSum _ fun i _ => (h i).integral_prod_left

set_option maxHeartbeats 2600000 in
/-- The norm-one quotient pairing of a parabolic periodization with a
cuspidal Eisenstein packet, on a sufficiently regular contour, is the
finite Weyl sum of compact-picture intertwining pairings times split
transforms of the target height profile. The hypotheses give absolute
integrability before unfolding and for the radical, Levi, spectral and
split exchanges. The Weyl data and the split Haar measure are fixed
independently of the test section and spectral coefficient. -/
theorem exists_integral_cuspidalWeylPacketPairing
    [Fintype (relativeWeylGroup fam.i)]
    [∀ U, Mono (CommGroupScheme.groupHom (fam.f U)).hom.hom.left]
    (hK : IsIwasawaCompact (fam.p fam.bot) K) (hKmax : IsMaximalCompactSubgroup F G K)
    (hKlevi : ∀ Q : StandardIndex F G fam.i fam.ν, IsMaximalCompactSubgroup F (fam.M Q)
      (K.comap (map F (fam.M Q) G (fam.l Q ≫ fam.p Q)).toMonoidHom))
    {N d : ℕ} (rho : MatrixRepresentation G (Fin N))
    (hsmooth : SmoothOfRelativeDimension d G.X.hom) (hρ : IsClosedSubgroup rho)
    (φ : A → ℂ)
    (hφ : fam.IsAutomorphicOn hsmooth (K.comap (ofInfinite F G).toMonoidHom) rho I φ)
    (hcusp : fam.IsCuspidalAlong I φ)
    (hφsplit : IsSplitComponentEquivariant (fam.p I) (fam.l I) φ)
    [SFinite (νU)] [SFinite (νM)] :
    ∃ (m : ℕ) (n : Fin m → normalizerPoints fam.i)
      (c : Fin m → (fam.M J ⟶ fam.M I)) (ret : Fin m → (P ⟶ M))
      (R : ℝ) (da : Measure B),
      (∃ e : Fin m ≃ fam.LeviMatchingWeylIndex I J,
        ∀ w, (e w).val = (QuotientGroup.mk (n w) : relativeWeylGroup fam.i)) ∧
      (∀ w, IsWeylConjugation (fam.p I) (fam.l I) p l (n w).val (c w)) ∧
      (∀ w, l ≫ ret w = 𝟙 M) ∧ da.IsHaarMeasure ∧ SigmaFinite da ∧
      ∀ {X : Type*} [MeasurableSpace X] (dτ : Measure X) [SFinite dτ]
        (lam : X → ComplexCharacterParameter F (fam.P I))
        (_ : ∀ t, (fam.rootPresentation I).IsRegularParameter
          (fam.isCompatible I).splitComponent.isCentralSplitTorus.1.1
          fam.maximalSplit.isSplitSubtorus.1 R (lam t))
        (E : X → ContinuousRationalFunctions F G) (V : ContinuousRationalFunctions F G)
        (coeff : X → ℂ) (f ψ : A → ℂ) (profile : B → ℂ),
        let hI := fam.isIwasawaCompact_of_minimal hK I
        let hJ := fam.isIwasawaCompact_of_minimal hK J
        let ν := fun w t => weylParameter (fam.l I) (c w) (ret w) (lam t)
        let op := fun w t => hI.intertwiningOperator hJ (fam.iU I) (fam.l I) (fam.iU J)
          (c w) (ret w) (n w).val φ (lam t)
        (∀ t, evaluate F G (E t) = hI.eisensteinSeries φ (lam t)) →
        (∀ g, evaluate F G V g = ∫ t, coeff t * evaluate F G (E t) g ∂dτ) →
        Measurable f → IsLeftInvariantUnder F G (rationalImage F p) f →
        (∀ u : AU, ∀ g, f (u.val * g) = f g) →
        IsSplitComponentEquivariant p l ψ →
        (∀ b k, fam.IsLeviCuspForm (K.comap (ofInfinite F G).toMonoidHom) rho J (ψBK ψ b k)) →
        (∀ b k (z : normOneSubgroup F M), fam.parabolicLeviTestSection J f b k z.val =
          ψBK ψ b k z.val * profile b) →
        Integrable (fun q : QP => f q.out.val * conj (evaluate F G V q.out.val)) dP →
        (∀ b k, Integrable (fam.constantTermLeviTestKernel J E coeff (gBK b k)
          (fam.parabolicLeviTestSection J f b k)) (Measure.prod (νM) (Measure.prod (νU) dτ))) →
        (∀ (k : K) (w : Fin m), Integrable (fun z : B × X => conj (coeff z.2 *
          fam.leviPairing J (hJ.parameterTwist (op w z.2) (ν w z.2)) (gBK z.1 k)
            (fun v => ψBK ψ z.1 k v * profile z.1))) ((dB da).prod dτ)) →
        let pair (q : QG) := parabolicRationalPeriodization p f q.out.val *
          conj (evaluate F G V q.out.val)
        Integrable pair dG ∧
          (∫ q, pair q ∂dG) =
            ∫ k, ∑ w, ∫ t, conj (coeff t) *
              ((∫ b, profile b * conj (parameterPower F P (ν w t) (relP b)) ∂da) *
                conj (fam.inducingLeviPairingAt J (op w t) ψ k.val)) ∂dτ ∂(dK hK.isCompact) := by
  classical
  obtain ⟨m, n, c, ret, hIndex, hW, hRet, _, R, hR⟩ :=
    eisensteinCuspidalWeylPairingHeights F G fam K hK hKmax hKlevi rho hsmooth hρ I φ hφ hcusp J
  obtain ⟨da, hda, hsf, hUnfold⟩ :=
    fam.exists_integral_parabolicPeriodization_eq_spectralLeviTest J hK
  let : SigmaFinite da := hsf
  refine ⟨m, n, c, ret, R, da, hIndex, hW, hRet, hda, hsf, ?_⟩
  intro X _ dτ _ lam hlam E V coeff f ψ profile hI hJ ν op
    hE hV hfm hf hN hψ hψc hSlice hInt hJoint hSplit pair
  let L (w : Fin m) (b : B) (t : X) (k : K) :=
    fam.leviPairing J (hJ.parameterTwist (op w t) (ν w t)) (gBK b k)
      (fun v => ψBK ψ b k v * profile b)
  have hL (b : B) (k : K) (t : X) :
      fam.leviPairing J (fam.constantTerm J (evaluate F G (E t))) (gBK b k)
        (fam.parabolicLeviTestSection J f b k) = ∑ w, L w b t k := by
    rw [fam.leviPairing_mul_test J _ _ (ψ₂ := ψBK ψ b k) (c := profile b) (hSlice b k), hE t,
      hR (lam t) (hlam t) (ψBK ψ b k) (hψc b k) (gBK b k), Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro w _
    have hscale := fam.leviPairing_mul_test J (hJ.parameterTwist (op w t) (ν w t)) (gBK b k)
      (ψ₁ := fun v => ψBK ψ b k v * profile b) (ψ₂ := ψBK ψ b k)
      (c := profile b) (fun _ => rfl)
    simp only [L]
    rw [hscale, fam.leviPairing_parameterTwist J hJ]
  have hφU : IsLeftInvariantUnder F G
      (parabolicUnipotentImage F (fam.p I) (fam.iU I)) φ :=
    fun x hx => hφ.1 x (Subgroup.mem_sup_left hx)
  let hUI := (fam.isUnipotentRadical I).1
  let hUJ := (fam.isUnipotentRadical J).1
  let : IsAffineHom (fam.U J).X.hom := isAffineHom_of_isAffine _
  let : LocallyOfFiniteType (fam.U J).X.hom := (hUJ.isClosedSubgroup.comp
    (fam.isCompatible J).parabolic.isClosedSubgroup).locallyOfFiniteType
  have hOp (w : Fin m) (t : X) : IsSplitComponentEquivariant p l (op w t) := by
    have hBal := intertwiningLeviHaarBalance_of_parabolics fam.connectedReductive
      (fam.isCompatible I).parabolic (fam.isUnipotentRadical I) (fam.isCompatible I).levi
      (fam.isCompatible J).parabolic (fam.isUnipotentRadical J) (fam.isCompatible J).levi (hW w)
    exact hI.intertwiningOperator_splitComponentEquivariant (fam.iU I) (fam.iU J)
      (hW w) hUI.isNormal hUJ.isNormal
      (hUI.isClosedSubgroup.comp (fam.isCompatible I).parabolic.isClosedSubgroup)
      hUJ.isUnipotent hJ (hRet w) hUJ.smooth hUJ.connectedSpace hUI.isUnipotent
      hφ.2.1.1 hφU hφsplit (lam t) (fun z _ => hBal z)
  obtain ⟨hPair, hEq⟩ := hUnfold dτ f V E coeff hfm hf hN hV hInt hJoint
  refine ⟨hPair, hEq.trans ?_⟩
  apply integral_congr_ae (Filter.Eventually.of_forall fun k => ?_)
  simp_rw [hL]
  let : SigmaFinite (dB da) :=
    SigmaFinite.withDensity_of_ne_top' fun _ => ENNReal.ofReal_ne_top
  rw [integral_conj_integral_sum (dB da) dτ coeff (fun w b t => L w b t k) (hSplit k)]
  apply Finset.sum_congr rfl
  intro w _
  exact fam.integral_spectral_leviPairing_parameterTwist_splitProfile J hJ da dτ
    (op w) (hOp w) hψ (ν w) coeff profile k (hSplit k w)

end Langlands.Global.StandardParabolicFamily
