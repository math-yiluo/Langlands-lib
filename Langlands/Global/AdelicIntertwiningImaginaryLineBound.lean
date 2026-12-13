import Langlands.Global.AdelicIntertwiningTwistedTrace
import Langlands.Global.AdelicNormOneInducedGramBound
import Langlands.Global.AdelicIntertwiningImaginaryIsometryProof
import Langlands.Global.LocalWavePacketMainTermFamilyProof
import Langlands.Global.LocalWavePacketMainTermWeylSets
import Langlands.Global.BoundedWavePacketGeometricInputsProof
import Langlands.Global.BoundedWavePacketReduction
import Langlands.Global.AdelicAutomorphicExponentDecompositionReduction
import Langlands.Global.AdelicEisensteinFamilyStandardSource
import Langlands.Global.AdelicLeviPairingExpansion
import Langlands.Global.AdelicSplitProfileLeviPairing
import Langlands.Global.AdelicParameterTwistCenterFiniteReduction
import Langlands.Global.AdelicParameterTwistAutomorphyReduction
import Langlands.Global.ImaginaryAxisCoordinates

/-! # Imaginary-axis bounds for meromorphic intertwining pairings -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory Set
open scoped CategoryTheory.MonObj ComplexConjugate
set_option autoImplicit false

namespace Langlands.Global

open Langlands.Analysis.Meromorphic

/-- Continuation from a right half-plane to a meromorphic function on the plane
which is holomorphic and uniformly bounded on the imaginary axis. -/
def HasBoundedImaginaryContinuation (f : ℂ → ℂ) : Prop :=
  ∃ (σ B : ℝ) (H : ℂ → ℂ), Meromorphic H ∧ (∀ z : ℂ, σ < z.re → H z = f z) ∧
    ∀ z : ℂ, z.re = 0 → AnalyticAt ℂ H z ∧ ‖H z‖ ≤ B

namespace StandardParabolicFamily

open GroupScheme AdelicGroupPoints Automorphic.GroupSchemeFunctions

variable {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  (fam : StandardParabolicFamily F G) [Fintype (relativeWeylGroup fam.i)]
  (I J : StandardIndex F G fam.i fam.ν)

attribute [local instance] StandardParabolicFamily.isClosedImmersion_p

omit [Fintype (relativeWeylGroup fam.i)] in
private theorem mono_family_f (L : StandardIndex F G fam.i fam.ν) :
    Mono (CommGroupScheme.groupHom (fam.f L)).hom.hom.left :=
  (fam.rootPresentation L).mono_groupHom_f
attribute [local instance] mono_family_f

local notation "P" => fam.P I
local notation "Q" => fam.P J
local notation "R" => fam.rootPresentation I
local notation "A" => AdelicGroupPoints F G

variable {K : Subgroup (AdelicGroupPoints F G)} (hI : IsIwasawaCompact (fam.p I) K)
  (hJ : IsIwasawaCompact (fam.p J) K)
  (π' : fam.P J ⟶ fam.M J) (w : Over.mk (𝟙 (Spec (CommRingCat.of F))) ⟶ G.X)
  (c : fam.M J ⟶ fam.M I) (hπ' : fam.l J ≫ π' = 𝟙 (fam.M J))
  (hw : IsWeylConjugation (fam.p I) (fam.l I) (fam.p J) (fam.l J) w c)
  {N d : ℕ} (rho : MatrixRepresentation G (Fin N)) (hs : SmoothOfRelativeDimension d G.X.hom)
  (hcalc : AdelicDifferentialCommutator F G hs)
  (hmax : IsMaximalCompactSubgroup F G K) (hrho : IsClosedSubgroup rho)

local notation "dK" => compactHaarProbability F G K hJ.isCompact
local notation "dM" => normOneRationalQuotientHaarMeasure F (fam.M J)
local notation "res" => fam.normOneInducedRestriction J (K := K)
local notation "op" => hI.intertwiningOperator hJ (fam.iU I) (fam.l I) (fam.iU J) c π' w
local notation "SqI" => IsSquareIntegrableInducedForm K hI.isCompact rho hs hcalc (fam.p I) (fam.iU I) (fam.l I)
local notation "SqJ" => IsSquareIntegrableInducedForm K hJ.isCompact rho hs hcalc (fam.p J) (fam.iU J) (fam.l J)

include hπ' hw hmax hrho in
set_option maxHeartbeats 3200000 in
/-- The compact average of a square-integrable expansion paired with an `L²` test
is bounded independently of the imaginary parameter in the coefficient domain. -/
theorem exists_imaginaryExpansion_pairing_bound
    {φ₀ : A → ℂ} (hφ₀ : SqI φ₀) {test : A → ℂ} (ht : MemLp (res test) 2 ((dK).prod dM))
    {m : ℕ} {ψ : Fin m → A → ℂ} (hψ : ∀ i, SqJ (ψ i))
    {b : Fin m → ComplexCharacterParameter F P → ℂ} {D : Set (ComplexCharacterParameter F P)}
    (hb : ∀ i, IsMeromorphicInCoordinatesOn (b i) D)
    (hexp : ∃ a : ℝ, ∀ lam, (R).IsRegularParameter (fam.isCompatible I).splitComponent.isCentralSplitTorus.1.1 fam.maximalSplit.isSplitSubtorus.1 a lam → ∀ g,
      op φ₀ lam g = ∑ i, b i lam * ψ i g) :
    ∃ B : ℝ, ∀ x : RealCharacterParameter F P, imaginaryParameter F P x ∈ D →
      ‖∫ z, (∑ i, b i (imaginaryParameter F P x) * res (ψ i) z) * conj (res test z)
        ∂(dK).prod dM‖ ≤ B := by
  have hG := fam.connectedReductive
  have hU := fam.isUnipotentRadical I
  have hV := fam.isUnipotentRadical J
  obtain ⟨π, hπ⟩ := leviProjectionExistence F G P (fam.M I) (fam.U I) (fam.A I)
    (fam.p I) (fam.iU I) (fam.l I) (fam.a I) R (fam.isCompatible I).splitComponent.isCentralSplitTorus.1.1 fam.maximalSplit.isSplitSubtorus.1 hG hU
  obtain ⟨μI, hμI, hcompI⟩ := wavePacketIwasawaCompatibleMeasureExistence F G P (fam.M I)
    (fam.U I) (fam.A I) (fam.p I) (fam.iU I) (fam.l I) (fam.a I) R (fam.isCompatible I).splitComponent.isCentralSplitTorus.1.1 fam.maximalSplit.isSplitSubtorus.1 hG hU K hI hmax
  obtain ⟨μJ, hμJ, hcompJ⟩ := wavePacketIwasawaCompatibleMeasureExistence F G Q (fam.M J)
    (fam.U J) (fam.A J) (fam.p J) (fam.iU J) (fam.l J) (fam.a J) (fam.rootPresentation J)
    (fam.isCompatible J).splitComponent.isCentralSplitTorus.1.1 fam.maximalSplit.isSplitSubtorus.1 hG hV K hJ hmax
  obtain ⟨T, hT'⟩ := hw.exists_realWeylParameter_linearEquiv (fam.isCompatible I).levi
    (fam.isCompatible J).levi hπ hπ'
  let : FiniteDimensional ℂ (ComplexCharacterParameter F P) := EisensteinLine.finiteDimensional_parameters R hG
  let : FiniteDimensional ℝ (RealCharacterParameter F P) :=
    ImaginaryAxis.finiteDimensional_real (X := rationalCharacters P)
  let n := Module.finrank ℝ (RealCharacterParameter F P)
  let e : (Fin n → ℝ) ≃ₗ[ℝ] RealCharacterParameter F P := (Module.finBasis ℝ _).equivFun.symm
  let e' := e.trans T
  have he (x : Fin n → ℝ) : e' x = realWeylParameter (fam.l I) c π' (e x) :=
    DFunLike.congr_fun hT' (e x)
  obtain ⟨β, hβ, hbcs, hb1⟩ := BoundedWavePacket.exists_weight n
  let s := inducedInnerProduct K hI.isCompact (fam.p I) (fam.l I) μI e β φ₀ φ₀
  obtain ⟨B, -, hB⟩ := fam.exists_normOneInducedRestriction_pairing_bound J hJ.isCompact
    rho hs hcalc μJ e' hβ hb1 hψ ht s
  refine ⟨B, fun x hx => hB (fun i => b i (imaginaryParameter F P x)) ?_⟩
  exact intertwiningImaginaryIsometry F G P (fam.M I) (fam.U I) Q (fam.M J) (fam.U J)
    (fam.A I) (fam.p I) (fam.iU I) (fam.l I) (fam.a I) R (fam.isCompatible I).splitComponent.isCentralSplitTorus.1.1 fam.maximalSplit.isSplitSubtorus.1 (fam.p J) (fam.iU J)
    (fam.l J) π' w c hG hU (fam.isCompatible J).parabolic hV (fam.isCompatible J).levi
    (fam.isIso_subgroupMultiplication_levi_radical J) hπ' hw K hI hJ rho hs hcalc hmax hrho
    μI μJ hcompI hcompJ e e' he β β hβ hbcs hb1 hβ hbcs hb1 1 m (fun _ => φ₀)
    (fun _ => ψ) (fun _ => b) D (fun _ => hφ₀) (fun _ => hψ) (fun _ => hb) (fun _ => hexp)
    (fun _ => b) D (fun _ => hb) (fun _ _ _ _ => rfl) x 0 0 hx

include hπ' hw hmax hrho in
set_option maxHeartbeats 4200000 in
/-- On a transverse line carrying the imaginary axis into the imaginary parameters,
the compact average of the norm-one Levi pairing admits a bounded holomorphic trace
on that axis. The source may have an additional fixed imaginary twist. -/
theorem hasBoundedImaginaryContinuation_inducingLeviPairingAt
    {φ₀ φ test : A → ℂ} (hφ₀ : SqI φ₀)
    (hφ : IsAutomorphicFunctionOn F G hs hcalc
      (parabolicQuotientSubgroup F (fam.p I) (fam.iU I) (fam.l I))
      (K.comap (ofInfinite F G).toMonoidHom) rho φ)
    (y : RealCharacterParameter F P)
    (htw : ∀ g, φ g = φ₀ g * hI.heightPower (imaginaryParameter F P y) g)
    (ht : MemLp (res test) 2 ((dK).prod dM))
    (v : ComplexCharacterParameter F P)
    (hv : IsTransverseRegularParameterLine R
      (fam.isCompatible I).splitComponent.isCentralSplitTorus.1.1
      fam.maximalSplit.isSplitSubtorus.1 v)
    (him : ∀ z : ℂ, z.re = 0 → z • v ∈ Set.range (imaginaryParameter F P)) :
    HasBoundedImaginaryContinuation (fun z =>
      ∫ k : K, fam.inducingLeviPairingAt J (op φ (z • v)) test k.val ∂dK) := by
  have hG := fam.connectedReductive
  have hU := fam.isUnipotentRadical I
  have hV := fam.isUnipotentRadical J
  have hm := fam.isIso_subgroupMultiplication_levi_radical J
  have hA := (fam.isCompatible I).splitComponent.isCentralSplitTorus.1.1
  have hT := fam.maximalSplit.isSplitSubtorus.1
  obtain ⟨m, ψ, b, D, hψ, hD, hb, a, ha⟩ :=
    MainTermFamily.intertwiningSquareIntegrableExpansion F G P (fam.M I) (fam.U I) Q
      (fam.M J) (fam.U J) (fam.A I) (fam.A J) (fam.p I) (fam.iU I) (fam.l I)
      (fam.a I) R hA hT (fam.p J) (fam.iU J) (fam.l J) (fam.a J)
      (fam.rootPresentation J) π' w c hG hU hV hm hπ' hw K hI hJ rho hs hcalc φ₀ hmax hrho hφ₀
  obtain ⟨B, hB⟩ := fam.exists_imaginaryExpansion_pairing_bound I J hI hJ π' w c hπ' hw
    rho hs hcalc hmax hrho hφ₀ ht hψ hb ⟨a, ha⟩
  let S := {z : ℂ | z.re = 0}
  let lam (z : ℂ) := z • v + imaginaryParameter F P y
  have hshift (z : ℂ) (hz : z ∈ S) : lam z ∈ Set.range (imaginaryParameter F P) := by
    obtain ⟨x, hx⟩ := him z hz
    exact ⟨x + y, by rw [map_add, hx]⟩
  obtain ⟨σ, hσ⟩ := translatedIntertwiningExpansion_trace R hA hT
    (fam.p J) (fam.iU J) (fam.l J) π' w c hG hU (fam.isCompatible J).parabolic hV
    (fam.isCompatible J).levi hm hπ' hw hI hJ rho hs hcalc φ hmax hrho hφ v hv φ₀ y htw
    ψ b hb a ha S (fun z hz => hD (hshift z hz))
  let pt (x : K × NormOneRationalQuotient F (fam.M J)) :=
    AdelicGroupPoints.map F Q G (fam.p J)
      (AdelicGroupPoints.map F (fam.M J) Q (fam.l J) x.2.out.val) * x.1.val
  have hpt (x : K × NormOneRationalQuotient F (fam.M J)) (ν : ComplexCharacterParameter F Q) :
      hJ.heightPower ν (pt x) = 1 := by
    have he := fam.heightPower_normOneLevi_mul_self J hJ x.2.out ν x.1.val
    rw [map_comp_apply_of_hom] at he
    exact he.trans (by simpa only [one_mul, hJ.heightPower_one] using
      hJ.heightPower_mul_right ν 1 x.1.property)
  let coeff (i : Fin m) (z : ℂ) := b i (lam z)
  have hint (i : Fin m) : Integrable (fun x => res (ψ i) x * conj (res test x))
      ((dK).prod dM) :=
    (fam.memLp_normOneInducedRestriction J hJ.isCompact rho hs hcalc (hψ i)).integrable_mul ht.star
  obtain ⟨σ', H, hH, hright, haxis⟩ := HasMeromorphicLineTrace.integral ((dK).prod dM)
    coeff (fun i => res (ψ i)) (fun x => conj (res test x)) hint (S := S)
    (fun x => (hσ (pt x) (hpt x)).2)
  refine ⟨max σ σ', B, H, hH, ?_, ?_⟩
  · intro z hz
    rw [hright z ((le_max_right _ _).trans_lt hz)]
    let : IsFiniteMeasure dM :=
      connectedReductiveFiniteVolume F (fam.M J) (fam.isCompatible J).levi.isConnectedReductive
    have hi : Integrable (fun x => (∑ i, coeff i z * res (ψ i) x) * conj (res test x))
        ((dK).prod dM) := by
      simp only [Finset.sum_mul, mul_assoc]
      exact integrable_finsetSum _ fun i _ => (hint i).const_mul _
    refine (integral_prod _ hi).trans ?_
    refine integral_congr_ae (ae_of_all _ fun k => ?_)
    unfold inducingLeviPairingAt leviPairing
    refine integral_congr_ae (ae_of_all _ fun q => ?_)
    simp only [leviPairingIntegrand, map_comp_apply_of_hom]
    exact congrArg (· * conj (res test (k, q)))
      ((hσ (pt (k, q)) (hpt (k, q))).1 z ((le_max_left _ _).trans_lt hz))
  · intro z hz
    obtain ⟨han, he⟩ := haxis z hz
    refine ⟨han, ?_⟩
    rw [he]
    obtain ⟨x, hx⟩ := hshift z hz
    have hbound := hB x (hD ⟨x, rfl⟩)
    rw [hx] at hbound
    exact hbound

end StandardParabolicFamily
end Langlands.Global
