import Langlands.Shimura.PEL.RightFrame.HarrisTaylorCMKottwitzCoefficientPurity
import Langlands.Shimura.PEL.RightFrame.HarrisTaylorCMKottwitzCoefficientVanishing
import Langlands.Shimura.PEL.HarrisKottwitzLocalPointWeight

/-! # Closed-fibre coefficient purity from local abelian models -/

noncomputable section

open _root_.AlgebraicGeometry CategoryTheory IsLocalRing Opposite
open scoped TensorProduct

set_option autoImplicit false
set_option quotPrecheck false
set_option hygiene false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

namespace Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel.RightFrame

open NumberField _root_.Algebra Langlands.AbelianScheme HarrisPolarizedWeilLevel
open Langlands.AlgebraicGeometry Langlands.AlgebraicGeometry.Picard Langlands.Scheme.Modules
open Langlands.Global AdelicFunctoriality Langlands.GaloisRepresentation
open Langlands.Geometry Langlands.Shimura.Coefficients Langlands.Shimura.PEL.HarrisKottwitz

variable {E F A : Type}
  [Field E] [NumberField E] [IsTotallyReal E]
  [Field F] [NumberField F] [IsTotallyComplex F] [IsCMField F]
  [Algebra E F] [IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ F A]
  {n : ℕ} (D : CentralSimpleUnitaryData E F A n)
  {L : Type} [Field L] [NumberField L] [IsCMField L]
  [IsQuadraticExtension ℚ L] [Algebra L F]
  {τ₀ : L →+* ℂ}
  (C : HarrisSignatureCharts D.toSecondKindInvolution n
    (harrisCMSection E (algebraMap L F) τ₀))
  (preservation : pullbackTensorComparisonIsIsoStatement.{0})
  (composition : PullbackTensorCompositionStatement.{0})
  (unitCoherence : PullbackTensorUnitCoherenceStatement.{0})
  (associativity : ExplicitPullbackTensorAssociativityStatement.{0})
  (comparison : TensorMonoidalLeftUnitorComparisonStatement.{0})
  (symmetry : PullbackTensorSymmetryStatement.{0})
  (stability : PicardZeroPullbackStatement.{0})
  (square : MumfordBundlePicardZeroStatement.{0})
  (universality : PicardZeroUniversalBaseChangeStatement.{0})
  (dualityNaturality : DualAbelianBaseChangeNaturalityStatement.{0})
  (polarizationStability : PolarizationBaseChangeStatement.{0})
  (compatibility : RelativeFiniteWeilTransitionStatement.{0})
  (h : Global.RationalProfiniteIntegerAdeleComparison)
  (htor : TorsionFiniteEtaleStatement.{0})

variable (q : CMRepresentabilityStatement D C preservation composition unitCoherence
  associativity comparison symmetry stability square universality dualityNaturality
  polarizationStability compatibility h htor)
  (U : SmallCMLevel D) [Module.Finite ℚ A]
  {K : Type} [Field K] [NumberField K]
  {W : Type} [AddCommGroup W] [Module K W] [Module.Finite K W]
  (ρ : (D.rationalInvolution.baseChange K).AlgebraicRepresentation W)
  (existence : RelativeDualSchemeExistenceStatement.{0})
  (geometry : RelativeDualSchemeGeometryStatement.{0})
  (hRigid : ∀ U : SmallCMLevel D, CMGeometricCoarseRigidity D C preservation composition
    unitCoherence associativity comparison symmetry stability square universality
    compatibility h htor U.obj)
local notation "chosen" => chosenCMLevelRepresentation D C preservation composition unitCoherence
  associativity comparison symmetry stability square universality dualityNaturality
  polarizationStability compatibility h htor q
local notation "B" => ((chosen) U).base
local notation "Fv" v:max => FiniteCompletion F v
local notation "Ω" v:max => AlgebraicClosure (Fv v)
local notation "O" v:max => IsDedekindDomain.HeightOneSpectrum.valuationSubringAtPrime F v
local notation "sp[" f "]" => Spec.map (CommRingCat.ofHom f)
local notation "β" v:max => sp[(algebraMap (Fv v) (Ω v)).comp (FinitePlace.embedding v)]
local notation "cΩ" v:max => _root_.ConnectedComponents.mk (Classical.arbitrary (Spec (.of (Ω v))))
local notation "c" v:max s:max => componentMap s (cΩ v)
local notation "X" v:max s:max => componentCMBase D C preservation composition unitCoherence
  associativity comparison symmetry stability square universality B (c v s)
local notation "f" s:max hs:max => cmHarrisPointComponentMap D C preservation composition unitCoherence
  associativity comparison symmetry stability square universality s hs
local notation "jf" v:max s:max hs:max => (HarrisGeometricPoint.identity (Ω v)).comp (f s hs).hom.left
local notation "admissible" Y:max => componentwiseAdmissibleCMBase_of_relativeDual D C
  preservation composition unitCoherence associativity comparison symmetry stability square
  universality existence geometry Y
local notation "b" v:max s:max => cmHarrisComponentInclusion D C preservation composition unitCoherence
  associativity comparison symmetry stability square universality B (c v s) (admissible (X v s).obj)
local notation "repr" v:max s:max hs:max => cmHarrisFramedRepresentative D C preservation composition unitCoherence
  associativity comparison symmetry stability square universality dualityNaturality
  polarizationStability compatibility h htor chosen U (admissible (X v s).obj) (jf v s hs) (b v s)

/-- The abelian schemes of the framed representatives at local Frobenius-fixed
points admit good models after finite extension of the completion. -/
def CMHarrisFixedPointLocalGoodReductionStatement : Prop :=
  ∀ (v : Global.FinitePlace F) (j : ℕ) (_ : 0 < j) (s : Spec (.of (Ω v)) ⟶ (B).obj.left)
    (hs : s ≫ (B).obj.hom = β v) (_ : sp[(geometricFrobeniusLift v ^ j).toRingHom] ≫ s = s),
    letI := auxiliaryStarRing D C
    HasFiniteLocalGoodReduction v (jf v s hs).hom (repr v s hs).1.1.actionObj.abelianScheme

private theorem harrisCoefficientPrime_eq_natGenerator (ℓ : Global.FinitePlace ℚ) :
    (Rat.HeightOneSpectrum.primesEquiv ℓ).val = harrisCoefficientPrime ℓ := by
  let e := Rat.IsIntegralClosure.intEquiv (𝓞 ℚ)
  have he : (harrisCoefficientPrime ℓ : ℤ) ∈ ℓ.asIdeal.map e := by
    simpa only [map_natCast] using Ideal.mem_map_of_mem e (harrisCoefficientPrime_mem ℓ)
  have hdvd := (Rat.HeightOneSpectrum.natGenerator_dvd_iff ℓ).2 he
  exact ((Nat.dvd_prime (harrisCoefficientPrime_prime ℓ)).mp hdvd).resolve_left
    (Rat.HeightOneSpectrum.prime_natGenerator ℓ).ne_one

omit [IsTotallyComplex F] [IsCMField F] in
private theorem coefficientPrime_ne_zero_in_residue (v : Global.FinitePlace F)
    (ℓ : Global.FinitePlace ℚ) (hv : (harrisCoefficientPrime ℓ : 𝓞 F) ∉ v.asIdeal) :
    ((Rat.HeightOneSpectrum.primesEquiv ℓ).val : ResidueField (O v)) ≠ 0 := by
  rw [harrisCoefficientPrime_eq_natGenerator]
  have hu : IsUnit (harrisCoefficientPrime ℓ : O v) := by
    simpa only [map_natCast] using IsLocalization.map_units (O v)
      (⟨(harrisCoefficientPrime ℓ : 𝓞 F), hv⟩ : v.asIdeal.primeCompl)
  simpa only [map_natCast] using (hu.map (residue (O v))).ne_zero

set_option maxHeartbeats 8000000 in
/-- Good reduction for the framed abelian varieties at the lifted points
suffices for pointwise purity on every smooth proper coefficient model. -/
theorem cmHarrisCoefficientPointwisePurity_of_localGoodReduction
    (hgood : CMHarrisFixedPointLocalGoodReductionStatement D C preservation composition
      unitCoherence associativity comparison symmetry stability square universality dualityNaturality
      polarizationStability compatibility h htor q U existence geometry) :
    CMHarrisCoefficientPointwisePurityStatement D C preservation composition unitCoherence
      associativity comparison symmetry stability square universality dualityNaturality
      polarizationStability compatibility h htor q ρ existence geometry hRigid U := by
  intro w hw v ℓ M lam
  let := harrisCoefficientComponentAlgebra K ℓ lam
  by_cases hv : (harrisCoefficientPrime ℓ : 𝓞 F) ∈ v.asIdeal
  · exact cmHarrisCoefficientPointwisePure_of_residuePrime D C preservation composition
      unitCoherence associativity comparison symmetry stability square universality dualityNaturality
      polarizationStability compatibility h htor q ρ existence geometry U (hRigid U) ℓ hv M lam w
  apply coefficientModel_isPointwisePure_of_genericPointFrobenius v M (FiniteCompletion K lam.1) w
  intro j hj s hs hσ ι
  have hweight : ρ.HasRationalScalarWeight w := fun t x => hw _ t rfl x
  exact cmHarrisCoefficientPoint_hasWeilEigenvalues_of_localGoodReduction D C preservation composition
    unitCoherence associativity comparison symmetry stability square universality dualityNaturality
    polarizationStability compatibility h htor q U ρ ℓ existence geometry (hRigid U)
    v s hs hσ hweight hj (coefficientPrime_ne_zero_in_residue v ℓ hv) (hgood v j hj s hs hσ) lam ι

end Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel.RightFrame
