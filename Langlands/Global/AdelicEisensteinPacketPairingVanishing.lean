import Langlands.Global.AdelicEisensteinRelativePacketCalculus
import Langlands.Global.AdelicNormOneInvariantTest
import Langlands.Global.AdelicNormOneMixedPairingIntegrability
import Langlands.Global.AdelicNormOneMonicPacketPairing
import Langlands.Global.AdelicContinuedEisensteinCenterMonicEquation
import Langlands.Global.AdelicProperParabolicCentralRay
import Langlands.Global.AdelicWeakOrthogonalityRankZero
import Langlands.GroupScheme.Rational.StandardParabolicOrderProof
import Langlands.GroupScheme.Rational.StandardParabolicEndpointsProof

/-! # Dense open vanishing of the tested Eisenstein packet pairing -/

noncomputable section

open AlgebraicGeometry CategoryTheory MeasureTheory Set TopologicalSpace
open scoped CategoryTheory.MonObj ContDiff Distributions TensorProduct

set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Global

open GroupScheme AdelicGroupPoints InfiniteAdelicGroupPoints Automorphic.GroupSchemeFunctions
  Langlands.Analysis.Meromorphic

variable {F : Type} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]

attribute [local instance] StandardParabolicFamily.isClosedImmersion_p

local notation "A" => AdelicGroupPoints F G
local notation "S" => FinitePlotSmoothRationalFunctions F G
local notation "Ev" => finitePlotSmoothEvaluation F G
local notation "Q" => NormOneRationalQuotient F G
local notation "dG" => normOneRationalQuotientHaarMeasure F G

/-- The unit-translate pairing of a proper-source Eisenstein packet with a logarithmically
square-integrable test is absolutely integrable and zero for spectral tests supported in
one dense open set, given the order-zero Siegel decay of wave packets. -/
def EisensteinPacketPairingVanishingStatement : Prop :=
  WavePacketSiegelDecayStatement →
  ∀ (fam : StandardParabolicFamily F G) {K : Subgroup A} (_hK : IsIwasawaCompact (fam.p fam.bot) K)
    {N d : ℕ} (rho : MatrixRepresentation G (Fin N)) (hsmooth : SmoothOfRelativeDimension d G.X.hom)
    (hcalc : AdelicDifferentialCommutator F G hsmooth),
    IsMaximalCompactSubgroup F G K → IsClosedSubgroup rho →
    ∀ (J : StandardIndex F G fam.i fam.ν), J ≠ fam.top →
    ∀ (hKJ : IsIwasawaCompact (fam.p J) K)
      (r : ParabolicRootPresentation (fam.p J) (fam.l J) (fam.a J))
      [Mono r.data.i.hom.hom.left] [Fintype (relativeWeylGroup r.data.i)]
      [Mono (CommGroupScheme.groupHom r.data.f).hom.hom.left]
      (hA : IsSplitTorus (fam.A J).toGrp) (hT : IsSplitTorus r.data.T.toGrp)
      (φ Φ : A → ℂ),
    IsSquareIntegrableInducedForm K hKJ.isCompact rho hsmooth hcalc (fam.p J) (fam.iU J) (fam.l J) φ →
    IsLogSquareIntegrableAutomorphicForm F G K rho hsmooth hcalc Φ →
    ∀ (E : ComplexCharacterParameter F (fam.P J) → A → ℂ)
      (D : Set (ComplexCharacterParameter F (fam.P J))),
    Set.range (imaginaryParameter F (fam.P J)) ⊆ D →
    (∀ g, IsMeromorphicInCoordinatesOn (fun lam => E lam g) D) →
    (∃ R : ℝ, ∀ lam, r.IsRegularParameter hA hT R lam → E lam = hKJ.eisensteinSeries φ lam) →
    ∀ {n : ℕ} (e : (Fin n → ℝ) ≃ₗ[ℝ] RealCharacterParameter F (fam.P J)),
    ∃ U₀ : Set (Fin n → ℝ), IsOpen U₀ ∧ Dense U₀ ∧
      ∀ β : (Fin n → ℝ) → ℝ, ContDiff ℝ ∞ β → HasCompactSupport β → tsupport β ⊆ U₀ →
        let pair (q : Q) :=
          (∫ x, (β x : ℂ) * E (imaginaryParameter F (fam.P J) (e x))
            (q.out : normOneSubgroup F G).val) * starRingEnd ℂ (Φ (q.out : normOneSubgroup F G).val)
        Integrable pair dG ∧ ∫ q, pair q ∂dG = 0

set_option maxHeartbeats 6900000 in
theorem eisensteinPacketPairingVanishing : EisensteinPacketPairingVanishingStatement (F := F) (G := G) := by
  intro hDecay fam K hK N d rho hsmooth hcalc hmax hrho J hJ hKJ r _ _ _ hA hT φ Φ hφ hΦ
    E D hD hE hreg n e
  let hG := fam.connectedReductive
  have hN : 0 < N := by
    rcases Nat.eq_zero_or_pos N with h0 | hN
    · subst h0
      exact absurd (fam.standardIndex_eq_top_of_rank_zero rho hrho J) hJ
    · exact hN
  have hProper : SubgroupFunctor.range (fam.p J) ≠ ⊤ := by
    intro hTop
    apply hJ
    apply (standardParabolicOrder F G hG fam.T fam.i fam.maximalSplit fam.ν fam.generic).2
    exact (fam.isCompatible J).parabolic_eq.symm.trans (hTop.trans
      (standardParabolicEndpoints F G hG fam.T fam.i fam.maximalSplit fam.ν fam.generic).2.2.1.symm)
  let X := Fin n → ℝ
  let B := 𝓓((⊤ : Opens X), ℂ)
  let proj := eisensteinRelativeParameterProjection r hG
  let act := adelicEnvelopingAction F G hsmooth hcalc
  let lam (x : X) := imaginaryParameter F (fam.P J) (proj (e x))
  obtain ⟨f, packet, hf, hDiff, hInv, hOn, hRapid⟩ :=
    eisensteinRelativePacketCalculus fam hK rho hsmooth hcalc hmax hN hrho J hKJ r hA hT φ hφ
      E D hD hE hreg e
  obtain ⟨g, hg, hgInv, hgOn⟩ := normOneInvariantTest K rho hsmooth hcalc hmax hrho Φ hΦ
  have hgFin : IsAdelicCenterFinite F G hsmooth hcalc g :=
    ((isAutomorphicFunctionOn_evaluate_iff F G hsmooth hcalc rho _ g).mp hg.1).2.1
  have hInt (b : B) (u v : AdelicEnvelopingAlgebra F G hsmooth) :
      Integrable (fun q => normOnePairingSlice 1 (act u (packet b)) q *
        star (normOnePairingSlice 1 (act v g) q)) dG :=
    normOneMixedPairingIntegrability fam K hK rho hsmooth hcalc hmax hrho (packet b) g (hRapid hDecay b) hg u v
  obtain ⟨ray, C, hCs, hC0, hCadd, hCent, hSplit, hLog, hCpos⟩ :=
    properParabolicPositiveModulusRay r hG hProper (fam.leviSmooth J)
  obtain ⟨m, z, hMono⟩ := continuedEisensteinCenterMonicEquation hsmooth hcalc (fam.iU J) (fam.l J)
    r hA hT hKJ rho eisensteinMeromorphicContinuation.{0} hG (fam.isUnipotentRadical J)
    (fam.isIso_subgroupMultiplication_levi_radical J) hN hrho hmax φ hφ (fam.leviSmooth J)
    ray C hCs hC0 hCadd hCent hSplit hLog
  let c₀ := complexParameterPairing F (fam.P J) (halfModulusParameter F (fam.P J)) C
  let scalar : ComplexCharacterParameter F (fam.P J) →ₗ[ℂ] ℂ :=
    { toFun := fun p => complexParameterPairing F (fam.P J) p C
      map_add' a b := by simp only [map_add, LinearMap.add_apply]
      map_smul' t a := by simp only [map_smul, LinearMap.smul_apply, RingHom.id_apply] }
  let ell : X →L[ℝ] ℂ := ((scalar.restrictScalars ℝ).comp
    ((imaginaryParameter F (fam.P J)).comp (proj.comp e.toLinearMap))).toContinuousLinearMap
  have hNon : ∃ v : X, ell v ≠ 0 := by
    let modulus := parabolicModulusRealParameter F (fam.P J)
    refine ⟨e.symm modulus, ?_⟩
    change complexParameterPairing F (fam.P J) (imaginaryParameter F (fam.P J)
      (proj (e (e.symm modulus)))) C ≠ 0
    rw [e.apply_symm_apply, show proj modulus = modulus from
      eisensteinRelativeParameterProjection_modulus r hG, ConstantTermDecay.complexParameterPairing_imaginaryParameter]
    simp only [modulus, parabolicModulusRealParameter, realParameterPairing_tmul, one_mul]
    exact mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr hCpos.ne')
  let κ (x : X) := c₀ + ell x
  have hκ : ContDiff ℝ ∞ κ := contDiff_const.add ell.contDiff
  have hScalar (x : X) :
      complexParameterPairing F (fam.P J) (halfModulusParameter F (fam.P J) + lam x) C = κ x := by
    change complexParameterPairing F (fam.P J) (halfModulusParameter F (fam.P J) + lam x) C =
      c₀ + complexParameterPairing F (fam.P J) (lam x) C
    simp only [map_add, LinearMap.add_apply, c₀]
  have hEquation (x : X) : act (monicCenterOperator hsmooth z (κ x)) (f x) = 0 := by
    have hLam : lam x ∈ D := hD (mem_range_self (proj (e x)))
    apply finitePlotSmoothSlice_injective F G
    funext b
    change finitePlotSmoothSlice F G b (finitePlotSmoothEnvelopingAction F G hsmooth hcalc
      (monicCenterOperator hsmooth z (κ x)) (f x)) = finitePlotSmoothSlice F G b 0
    rw [finitePlotSmoothSlice_envelopingAction, map_zero]
    have hEval : evaluate F G (f x).val = E (lam x) := hf x
    have hSlice : (finitePlotSmoothSlice F G b (f x)).val = functionInfiniteSlice F G (E (lam x)) b := by
      funext y
      rw [finitePlotSmoothSlice_apply, hEval]
      rfl
    let slice : InfinitePlotSmoothFunctions F G :=
      ⟨functionInfiniteSlice F G (E (lam x)) b, hSlice ▸ (finitePlotSmoothSlice F G b (f x)).property⟩
    have hSlice' : slice = finitePlotSmoothSlice F G b (f x) := Subtype.ext hSlice.symm
    have h := (hMono E D hE hreg (lam x) hLam).2 b slice.property
    change plotSmoothEnvelopingAction F G hsmooth hcalc (monicCenterOperator hsmooth z
      (complexParameterPairing F (fam.P J) (halfModulusParameter F (fam.P J) + lam x) C)) slice = 0 at h
    simpa only [hScalar, hSlice'] using h
  let mulTest (j : ℕ) : B → B := Langlands.Analysis.multiplyTest (κ ^ j) (hκ.pow j)
  have hMonic (b : B) :
      packet (mulTest m b) + ∑ j : Fin m, act (z j).val (packet (mulTest j.val b)) = 0 := by
    apply finitePlotSmoothEvaluation_injective F G
    funext y
    let q₀ (x : X) := (mulTest m b) x * Ev (f x) y
    let q₁ (j : Fin m) (x : X) := (mulTest j.val b) x * Ev (act (z j).val (f x)) y
    have hq₀ : Integrable q₀ := by
      simpa only [q₀, map_one, Module.End.one_apply] using (hDiff (mulTest m b) 1 y).1
    have hq₁ (j : Fin m) : Integrable (q₁ j) := (hDiff (mulTest j.val b) (z j).val y).1
    have h₀ : Ev (packet (mulTest m b)) y = ∫ x, q₀ x := by
      simpa only [q₀, map_one, Module.End.one_apply] using (hDiff (mulTest m b) 1 y).2
    have h₁ (j : Fin m) : Ev (act (z j).val (packet (mulTest j.val b))) y = ∫ x, q₁ j x :=
      (hDiff (mulTest j.val b) (z j).val y).2
    have hPt (x : X) : q₀ x + ∑ j : Fin m, q₁ j x = 0 := by
      have h := congrArg (fun u : S => Ev u y) (hEquation x)
      simp only [monicCenterOperator, map_add, map_sum, map_smul, LinearMap.add_apply, Pi.add_apply,
        LinearMap.sum_apply, Finset.sum_apply, LinearMap.smul_apply, Pi.smul_apply, smul_eq_mul,
        map_one, Module.End.one_apply, map_zero, Pi.zero_apply] at h
      change κ x ^ m * b x * Ev (f x) y + ∑ j : Fin m,
        κ x ^ j.val * b x * Ev (act (z j).val (f x)) y = 0
      simpa only [mul_add, Finset.mul_sum, mul_left_comm (b x), ← mul_assoc, mul_zero] using
        congrArg (b x * ·) h
    simp only [map_add, map_sum, map_zero, Pi.add_apply, Finset.sum_apply, Pi.zero_apply, h₀, h₁]
    rw [← integral_finsetSum _ (fun j _ => hq₁ j),
      ← integral_add hq₀ (integrable_finsetSum _ (fun j _ => hq₁ j))]
    calc
      _ = ∫ _ : X, (0 : ℂ) := integral_congr_ae (ae_of_all _ fun x => by
        simpa only [Pi.add_apply, Finset.sum_apply] using hPt x)
      _ = 0 := integral_zero _ _
  obtain ⟨U₀, hUo, hUd, hZero⟩ := normOneMonicPacketPairing hG rho hsmooth hcalc hrho
    c₀ ell hNon m z packet g hgInv hgFin hInv hInt hMonic
  refine ⟨U₀, hUo, hUd, ?_⟩
  intro β hβ hβc hβU pair
  let b₀ (x : X) := (β x : ℂ)
  have hb₀ : tsupport b₀ = tsupport β := by
    apply congrArg closure
    ext x
    change (Complex.ofReal (β x) ≠ 0) ↔ β x ≠ 0
    exact not_congr Complex.ofReal_eq_zero
  have hb₀c : HasCompactSupport b₀ := by
    change IsCompact (tsupport b₀)
    rw [hb₀]
    exact hβc
  let b : B := ⟨b₀, Complex.ofRealCLM.contDiff.comp hβ, hb₀c, subset_univ _⟩
  have hbU : tsupport b ⊆ U₀ := by
    change tsupport b₀ ⊆ U₀
    rw [hb₀]
    exact hβU
  have hSlice (s : S) (q : Q) : normOnePairingSlice 1 s q = Ev s (q.out : normOneSubgroup F G).val := by
    have hmk : LeftCosetSpace.mk (rationalNormOneSubgroup F G) q.out = q := Quotient.out_eq q
    calc
      _ = normOnePairingSlice 1 s (LeftCosetSpace.mk (rationalNormOneSubgroup F G) q.out) :=
        congrArg _ hmk.symm
      _ = _ := by rw [normOnePairingSlice_mk, mul_one]; rfl
  have hPair : (fun q => normOnePairingSlice 1 (packet b) q * star (normOnePairingSlice 1 g q)) = pair := by
    funext q
    have hGq : Ev g (q.out : normOneSubgroup F G).val = Φ (q.out : normOneSubgroup F G).val :=
      hgOn (q.out : normOneSubgroup F G).property
    rw [hSlice, hSlice, hOn b (q.out : normOneSubgroup F G).property, hGq]
    rfl
  rw [← hPair]
  exact hZero b hbU

end Langlands.Global
