import Langlands.Global.AdelicTruncationCentralCovariance
import Langlands.Global.AdelicCharacteristicPairingContinuity
import Langlands.Global.AdelicCharacteristicRegionCompact
import Langlands.Global.AdelicEisensteinImaginaryJointContinuityReduction
import Langlands.Global.AdelicEisensteinJointRootHyperplaneProof
import Langlands.Global.AdelicWavePacketRationalInvariance
import Langlands.Global.AdelicWavePacketCompletenessReduction
import Langlands.Global.ImaginaryAxisCoordinates

/-! # Central covariance and continuity of the characteristic pairing of an Eisenstein series

`TruncationAnalyticAssemblyStatement` (module `Langlands.Global.AdelicTruncationAnalyticAssembly`)
derives the conclusion of Theorem 7.1 of P. Delorme, *On the spectral theorem of Langlands*
(Advances in Mathematics 426 (2023), journal pp. 25–26) for a family `E (ec (i x))` and a test
form `Φ` from six inputs. Two of them concern only the functions themselves:

* the *central covariance*: there are functions `a z`, entire in the complex coordinates, and
  numbers `b z` such that the central translate by `z ∈ 𝔄_G` multiplies `E (ec (i x))` by
  `a z (i x)` and `Φ` by `b z`, with `‖a z (i x) · conj (b z)‖ = 1`; this is the dependence on
  the central variable `Z` in Theorem 7.1;
* the *continuity and integrability* of the characteristic pairing: for every cutoff `T` the
  truncated pairing `Ω^T` of `E (ec (i x))` and `Φ` is continuous in `x`, and its integrand is
  integrable on the characteristic region.

This module proves both, without further hypotheses, for the continuation `E` of the Eisenstein
series of a square-integrable inducing form `φ` of a standard parabolic `P_P` (domain containing
the imaginary parameters) and a logarithmically square-integrable automorphic form `Φ`. The
central covariance comes from `centralTranslate_eisensteinContinuation`,
`differentiable_truncationCentralFactor`, `norm_truncationCentralFactor_imaginary` and
`centralTranslate_of_unitary_centralCharacter` (module
`Langlands.Global.AdelicTruncationCentralCovariance`); the continuity from the compactness of the
characteristic regions (`ArthurTruncation.characteristicRegion_compact`), the joint continuity of
`(x, g) ↦ E (i eI x) g` (`eisensteinImaginaryJointContinuityReduction` applied to
`eisensteinJointRootHyperplane`), the left invariance of the continuation under the rational
points (`eisensteinContinuation_leftRationalInvariant`) and
`characteristicPairingContinuity`. -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory Set
open scoped CategoryTheory.MonObj

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Global.StandardParabolicFamily

open GroupScheme GroupScheme.RealTorusSpace AdelicGroupPoints AdelicSiegelFactors ImaginaryAxis
  Automorphic.GroupSchemeFunctions Langlands.Analysis.Meromorphic

variable {F : Type} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  (fam : StandardParabolicFamily F G)
  {K : Subgroup (AdelicGroupPoints F G)} (hK : IsIwasawaCompact (fam.p fam.bot) K)
  (C : CompactFactors F G (Standard.unipotentScheme fam.i fam.ν ∅)
    (Standard.leviScheme fam.i fam.ν ∅))
  {d N : ℕ} (rho : MatrixRepresentation G (Fin N)) (hsmooth : SmoothOfRelativeDimension d G.X.hom)
  (hcalc : AdelicDifferentialCommutator F G hsmooth)

attribute [local instance] isClosedImmersion_p

local notation "Idx" => StandardIndex F G fam.i fam.ν
local notation "Fun" => (AdelicGroupPoints F G → ℂ)
local notation "Z" => fam.positiveSplitComponent fam.top
local notation "QHaar" => normOneRationalQuotientHaarMeasure F G
local notation "Param[" P "]" => ComplexCharacterParameter F (fam.P P)

/-- **Central covariance and continuity of the characteristic pairing of an Eisenstein series**
(inputs of `TruncationAnalyticAssemblyStatement`). Let `K` be maximal compact with Iwasawa
coverage `hK` for the minimal standard parabolic, `rho` a closed matrix embedding, `C` compact
factors with compact subgroup `K` satisfying the rational coverings (7.1), and `T₀` a base point.
Let `φ` be a square-integrable inducing form of the standard parabolic `P_P`, `hKP` the Iwasawa
coverage of `K` for `P_P`, `r` a root presentation of `P_P`, and `E` a family of functions with a
set `DE` of parameters containing the imaginary ones, meromorphic in coordinates with domain
`DE` and equal to the Eisenstein series of `φ` for `r`-regular parameters beyond some bound. Let
`ec` and `eI` be complex and real coordinates of the parameters of `P_P` with
`ec (i x) = i eI x`, and `Φ` a logarithmically square-integrable automorphic form. Then

* there are `a : 𝔄_G → ℂⁿ → ℂ` and `b : 𝔄_G → ℂ` such that every `a z` is entire,
  `centralTranslate z (E (ec (i x))) = a z (i x) • E (ec (i x))`,
  `centralTranslate z Φ = b z • Φ` and `‖a z (i x) * conj (b z)‖ = 1` for every `z` and `x`;
* for every cutoff `T` and every `z`, `x ↦ Ω^T` (the truncated pairing of `E (ec (i x))` and `Φ`
  at the central translate `z`) is continuous, and for every `x` its integrand is integrable on
  the characteristic region of `T`. -/
def EisensteinCentralContinuityStatement : Prop :=
  IsMaximalCompactSubgroup F G K → IsClosedSubgroup rho →
  C.compactSubgroup = K → ArthurTruncation.IsRationalCovering C →
  ∀ (T₀ : V fam.T) (P : Idx) (φ : Fun),
    IsSquareIntegrableInducedForm K hK.isCompact rho hsmooth hcalc (fam.p P) (fam.iU P)
      (fam.l P) φ →
  ∀ (hKP : IsIwasawaCompact (fam.p P) K)
    (r : ParabolicRootPresentation (fam.p P) (fam.l P) (fam.a P))
    [Mono r.data.i.hom.hom.left] [Fintype (relativeWeylGroup r.data.i)]
    [Mono (CommGroupScheme.groupHom r.data.f).hom.hom.left]
    (hA : IsSplitTorus (fam.A P).toGrp) (hT : IsSplitTorus r.data.T.toGrp)
    (E : Param[P] → Fun) (DE : Set Param[P]),
    Set.range (imaginaryParameter F (fam.P P)) ⊆ DE →
    (∀ g, IsMeromorphicInCoordinatesOn (fun lam => E lam g) DE) →
    (∃ R : ℝ, ∀ lam, r.IsRegularParameter hA hT R lam → E lam = hKP.eisensteinSeries φ lam) →
  ∀ {n : ℕ} (ec : (Fin n → ℂ) ≃ₗ[ℂ] Param[P])
    (eI : (Fin n → ℝ) ≃ₗ[ℝ] RealCharacterParameter F (fam.P P)),
    (∀ x, ec (imaginarySlice x) = imaginaryParameter F (fam.P P) (eI x)) →
  ∀ Φ : Fun, IsLogSquareIntegrableAutomorphicForm F G K rho hsmooth hcalc Φ →
    (∃ (a : Z → (Fin n → ℂ) → ℂ) (b : Z → ℂ), ∀ z, Differentiable ℂ (a z) ∧ ∀ x,
      fam.centralTranslate z (E (ec (imaginarySlice x))) =
          a z (imaginarySlice x) • E (ec (imaginarySlice x)) ∧
        fam.centralTranslate z Φ = b z • Φ ∧ ‖a z (imaginarySlice x) * starRingEnd ℂ (b z)‖ = 1) ∧
    ∀ (T : V fam.T) (z : Z),
      Continuous (fun x => fam.truncatedPairing hK C T₀ T z (E (ec (imaginarySlice x))) Φ) ∧
      ∀ x, IntegrableOn (fam.truncatedPairingIntegrand z (E (ec (imaginarySlice x))) Φ)
        (fam.truncationRegion hK C T₀ T) QHaar

/-- The central factor of `E` at `ec (i x) = i eI x` is `truncationCentralFactor P z (ec s)` at
`s = i x` (`centralTranslate_eisensteinContinuation`, using `i eI x ∈ DE`), entire in `s` and of
norm one on the imaginary parameters; the central character `ν` of `Φ` gives
`b z = parameterPower (i ν) (centralPoint z)`, of norm one. The characteristic region is compact,
`(x, g) ↦ E (ec (i x)) g` is continuous by the joint continuity of the continuation on the
imaginary axis, both `E (ec (i x))` and `Φ` are continuous and left invariant under the rational
points, and `characteristicPairingContinuity` concludes. -/
theorem eisensteinCentralContinuity :
    fam.EisensteinCentralContinuityStatement hK C rho hsmooth hcalc := by
  intro hMax hrho hCK hcov T₀ P φ hφ hKP r _ _ _ hA hT E DE hDE hEmer hEreg n ec eI hec Φ hΦ
  have hEI : ∀ x, E (ec (imaginarySlice x)) = E (imaginaryParameter F (fam.P P) (eI x)) :=
    fun x => by rw [hec x]
  have hDx : ∀ x, imaginaryParameter F (fam.P P) (eI x) ∈ DE := fun x => hDE ⟨eI x, rfl⟩
  refine ⟨?_, ?_⟩
  · -- Central covariance.
    obtain ⟨ν, hν⟩ := hΦ.2.1
    refine ⟨fun z s => fam.truncationCentralFactor P z (ec s),
      fun z => parameterPower F G (imaginaryParameter F G ν) (fam.centralPoint z), fun z => ?_⟩
    refine ⟨fam.differentiable_truncationCentralFactor P z ec, fun x => ⟨?_, ?_, ?_⟩⟩
    · rw [hEI x]
      have h := fam.centralTranslate_eisensteinContinuation hKP r hA hT hφ.2.1 E DE hEmer hEreg z
        (hDx x)
      rw [h]
      simp only [hec]
    · exact fam.centralTranslate_of_unitary_centralCharacter ν hν z
    · have hb : ‖parameterPower F G (imaginaryParameter F G ν) (fam.centralPoint z)‖ = 1 := by
        simp [parameterPower, Complex.norm_exp, complexParameterPairing_re,
          parameterRealPart_imaginaryParameter]
      rw [norm_mul, Complex.norm_conj, hb, mul_one]
      change ‖fam.truncationCentralFactor P z (ec (imaginarySlice x))‖ = 1
      rw [hec x]
      exact fam.norm_truncationCentralFactor_imaginary P z (eI x)
  · -- Continuity and integrability on the compact characteristic regions.
    intro T z
    have hcompact : IsCompact (fam.truncationRegion hK C T₀ T) :=
      ArthurTruncation.characteristicRegion_compact fam.connectedReductive fam.maximalSplit
        fam.coroots (fam.isIwasawaCompact_standardBot hK) fam.bijective_restrictToTorus_bot
        fam.generic C hCK hcov T₀ T
    have hjoint := eisensteinImaginaryJointContinuityReduction eisensteinJointRootHyperplane
      F G (fam.P P) (fam.M P) (fam.U P) (fam.A P) (fam.p P) (fam.iU P) (fam.l P) (fam.a P) r hA hT
      fam.connectedReductive (fam.isUnipotentRadical P) K hKP rho hsmooth hcalc φ hMax hrho hφ
      E DE hDE hEmer hEreg n eI
    have hcont : Continuous (Function.uncurry fun x => E (ec (imaginarySlice x))) := by
      have heq : (Function.uncurry fun x => E (ec (imaginarySlice x))) =
          fun q : (Fin n → ℝ) × AdelicGroupPoints F G =>
            E (imaginaryParameter F (fam.P P) (eI q.1)) q.2 := by
        funext q
        simp only [Function.uncurry, hEI]
      rw [heq]
      exact hjoint
    have hinv : ∀ x, IsLeftInvariantUnder F G (AdelicGroupPoints.rationalSubgroup F G)
        (E (ec (imaginarySlice x))) := fun x => by
      rw [hEI x]
      exact eisensteinContinuation_leftRationalInvariant hKP hφ.1.1 (fam.isUnipotentRadical P) r
        hA hT fam.connectedReductive hEmer hEreg (hDx x)
    exact fam.characteristicPairingContinuity hK C T₀ T z (fun x => E (ec (imaginarySlice x))) Φ
      hcompact hcont hΦ.1.2.1.1 hinv hΦ.1.1

end Langlands.Global.StandardParabolicFamily
