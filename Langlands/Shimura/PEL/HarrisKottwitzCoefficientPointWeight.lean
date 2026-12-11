import Langlands.Shimura.PEL.HarrisKottwitzCoefficientTateAction
import Langlands.Shimura.Coefficients.TateFrameCoefficientWeight

/-! # Harris coefficient weights from a Tate Frobenius comparison -/

open _root_.AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open scoped TensorProduct Padic

noncomputable section

namespace Langlands.AbelianScheme.Tate

/-- A positive power of `T` agrees with a positive power of finite-field
Tate Frobenius, with the same power of the residue cardinality. -/
def TateFrobeniusPowerComparison {ℓ : ℕ} [Fact ℓ.Prime]
    {V : Type} [AddCommGroup V] [Module ℚ_[ℓ] V]
    (T : Module.End ℚ_[ℓ] V) (Q : ℕ) : Prop :=
  ∃ (k : Type) (hk : Field k) (hfinite : Finite k),
    letI := hk
    letI := hfinite
    ∃ (X : AbelianScheme (Spec (.of k))) (d m : ℕ),
      0 < d ∧ 0 < m ∧ Nat.card k ^ m = Q ^ d ∧
      ∃ e : V ≃ₗ[ℚ_[ℓ]] PrimeAdic.Rational X (Scheme.specAlgebraicClosure k) ℓ,
        ∀ x : V, e ((T ^ d) x) = (rationalTateFrobenius X ℓ ^ m) (e x)

end Langlands.AbelianScheme.Tate

set_option quotPrecheck false
set_option hygiene false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

namespace Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel

open NumberField _root_.Algebra Langlands.AbelianScheme HarrisPolarizedWeilLevel
open Langlands.AlgebraicGeometry.Picard Langlands.Scheme.Modules
open Langlands.AlgebraicGeometry.FiniteEtale Langlands.GroupScheme
open Langlands.AlgebraicGeometry
open Langlands.Shimura.Coefficients Langlands.Geometry
open Langlands.LinearAlgebra Module.End
open EtaleDerivedSections EtaleInverseImage EtaleFrobeniusCorrespondenceLefschetz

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
  (p : Global.FinitePlace ℚ)
  (existence : RelativeDualSchemeExistenceStatement.{0})
  (geometry : RelativeDualSchemeGeometryStatement.{0})
  (hRigid : CMGeometricCoarseRigidity D C preservation composition
    unitCoherence associativity comparison symmetry stability square universality
    compatibility h htor U.obj)

local notation "chosen" => chosenCMLevelRepresentation D C preservation composition unitCoherence
  associativity comparison symmetry stability square universality dualityNaturality
  polarizationStability compatibility h htor q
local notation "B" => ((chosen) U).base
local notation "m" => harrisCoefficientPrime p
local notation "hm" => harrisCoefficientPrime_ne_zero p
local notation "system" => cmHarrisCoefficientSystem D C preservation composition
  unitCoherence associativity comparison symmetry stability square universality
  dualityNaturality polarizationStability compatibility h htor q U ρ p m hm
  existence geometry hRigid
local notation "Rcoeff" => HarrisCoefficientIntegers K p

variable {Ω : Type} [Field Ω] [IsAlgClosed Ω]
  {β : Spec (.of Ω) ⟶ Spec (.of F)}
  (s : Spec (.of Ω) ⟶ (B).obj.left) (hs : s ≫ (B).obj.hom = β)
  (σ : Spec (.of Ω) ≅ Spec (.of Ω)) (hσ : σ.hom ≫ s = s)

local notation "cΩ" => _root_.ConnectedComponents.mk (Classical.arbitrary (Spec (.of Ω)))
local notation "c" => componentMap s cΩ
local notation "X" => componentCMBase D C preservation composition unitCoherence
  associativity comparison symmetry stability square universality B c
local notation "f" => cmHarrisPointComponentMap D C preservation composition unitCoherence
  associativity comparison symmetry stability square universality s hs
local notation "FieldBase" => cmConnectedFieldTest D C preservation composition
  unitCoherence associativity comparison symmetry stability square universality β
local notation "jf" => (HarrisGeometricPoint.identity Ω).comp (f).hom.left
local notation "admissible" Y:max => componentwiseAdmissibleCMBase_of_relativeDual D C
  preservation composition unitCoherence associativity comparison symmetry stability square
  universality existence geometry Y
local notation "b" => cmHarrisComponentInclusion D C preservation composition unitCoherence
  associativity comparison symmetry stability square universality B c (admissible (X).obj)
local notation "repr" => cmHarrisFramedRepresentative D C preservation composition unitCoherence
  associativity comparison symmetry stability square universality dualityNaturality
  polarizationStability compatibility h htor chosen U (admissible (X).obj) jf b
local notation "hf" => cmHarrisPointComponentMap_fixed D C preservation composition unitCoherence
  associativity comparison symmetry stability square universality s hs σ.hom hσ
local notation "fixPoint" => (show σ.hom ≫ (jf).hom = (jf).hom from by
  change σ.hom ≫ (𝟙 _ ≫ (f).hom.left) = 𝟙 _ ≫ (f).hom.left
  simpa only [Category.id_comp] using (hf))
local notation "gamma" => pointPrecompositionAut (hs := (jf).finiteFibers) fixPoint
local notation "sectionsAt" => ((system) ⋙ inverseImage s Rcoeff) ⋙ sections (Spec (.of Ω)) Rcoeff

open Langlands.Global AdelicFunctoriality Langlands.AbelianScheme.Tate

variable (lam : FinitePlacesAbove K p)

local notation "Klam" => FiniteCompletion K lam.1
local instance : Algebra Rcoeff Klam := harrisCoefficientComponentAlgebra K p lam
local instance : lam.1.asIdeal.LiesOver p.asIdeal := lam.2
local notation "Bη" => (repr).1.1.actionObj.abelianScheme
local notation "coordinateEquiv" => localFrameToPrimeEquiv Bη h (repr).1.1.actionObj.action
  A (jf).hom p (repr).2.val.1
local notation "TateAction" => primeTateMonodromyAt (jf).hom (jf).finiteFibers htor
  (X).property.torsionUnits Bη p
local notation "coeffAction" => ρ.actVia (FiniteExtension.completionMap p lam.1).toRatAlgHom

local notation "ell" => (Rat.HeightOneSpectrum.primesEquiv p).val
local notation "T" => ((TateAction) gamma⁻¹).toLinearMap
local notation "P" => (limMap (pointSectionsPullback (system) s σ.hom hσ)).hom.baseChange Klam

private theorem rightFrame_pow {Coordinates V R : Type} [Monoid Coordinates] [CommRing R]
    [AddCommGroup V] [Module R V] (operator : Module.End R V) (frame : Coordinates → V)
    (a : Coordinates) (ha : ∀ x, operator (frame x) = frame (x * a)) (r : ℕ) (x : Coordinates) :
    (operator ^ r) (frame x) = frame (x * a ^ r) := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [pow_succ' operator r, Module.End.mul_apply, ih, ha, pow_succ a r, mul_assoc]

set_option maxHeartbeats 8000000 in
/-- A finite-field Frobenius comparison for inverse prime Tate monodromy
gives the scalar weight on the complex coefficient stalk. -/
theorem cmHarrisCoefficientPoint_hasWeilEigenvalues
    {w : ℤ} (hw : ρ.HasRationalScalarWeight w) {Q : ℕ} (hQ : 0 < Q)
    (hT : letI := auxiliaryStarRing D C
      TateFrobeniusPowerComparison (ℓ := ell) (T) Q)
    (ι : Klam →+* ℂ) :
    letI := ι.toAlgebra
    ∀ z : ℂ, HasEigenvalue ((P).baseChange ℂ) z →
      Cohomology.Weights.IsWeilNumber Q w z := by
  let : Algebra Klam ℂ := ι.toAlgebra
  let : Algebra K ℂ := (ι.comp (algebraMap K Klam)).toAlgebra
  let : IsScalarTower K Klam ℂ := IsScalarTower.of_algebraMap_eq' rfl
  let : IsSimpleRing A := D.simple
  let := auxiliaryStarRing D C
  let : Algebra ℚ (FiniteCompletion ℚ p) :=
    IsDedekindDomain.HeightOneSpectrum.instAlgebraAdicCompletion (𝓞 ℚ) ℚ p
  let : Algebra ℚ Klam :=
    IsDedekindDomain.HeightOneSpectrum.instAlgebraAdicCompletion (𝓞 K) K lam.1
  obtain ⟨k, hk, hfinite, Xk, d, fPower, hd, hfPower, hcard, specialization, hSpecialization⟩ := hT
  let := hk
  let := hfinite
  let i := cmHarrisCoefficientPointTateIntertwiner D C preservation composition unitCoherence
    associativity comparison symmetry stability square universality dualityNaturality
    polarizationStability compatibility h htor q U ρ p existence geometry hRigid s hs σ hσ lam
  let a := i.1
  intro z hz
  have hz' := (hasEigenvalue_baseChange_iff ℂ i.2.val («f» := (P))
    (g := ((coeffAction) a).toLinearMap) (fun x => by
      simpa only [LinearMap.comp_apply, LinearEquiv.coe_coe, a] using
        DFunLike.congr_fun i.2.property.1 x) z).mp hz
  let frame := (coordinateEquiv)
  let monodromy := (T)
  let pointElement : D.rationalInvolution.Points (FiniteCompletion ℚ p) →*
      (FiniteCompletion ℚ p ⊗[ℚ] A) :=
    (Units.coeHom (FiniteCompletion ℚ p ⊗[ℚ] A)).comp
      ((D.rationalInvolution.baseChange (FiniteCompletion ℚ p)).underlyingUnit)
  have hFrame (x : FiniteCompletion ℚ p ⊗[ℚ] A) :
      monodromy (frame x) = frame (x * pointElement a) :=
    i.2.property.2 x
  have hpow (r : ℕ) (x : FiniteCompletion ℚ p ⊗[ℚ] A) :
      (monodromy ^ r) (frame x) = frame (x * pointElement (a ^ r)) :=
    (rightFrame_pow monodromy frame (pointElement a) hFrame r x).trans
      (congrArg (fun y => frame (x * y)) (map_pow pointElement a r).symm)
  let e := frame.trans (specialization.restrictScalars ℚ)
  refine ρ.isWeilNumber_of_tateFrobenius_frame_pow hw
    (FiniteExtension.completionMap p lam.1).toRatAlgHom a Xk ell hQ hd hfPower hcard e ?_ z hz'
  intro x
  exact (hSpecialization (frame x)).symm.trans
    (congrArg specialization (hpow d x))

end Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel

