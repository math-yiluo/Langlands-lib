import Langlands.Shimura.PEL.HarrisKottwitzLocalGoodReduction
import Langlands.Shimura.PEL.HarrisKottwitzCoefficientPurityReduction

/-! # Harris stalk weights from finite local good reduction -/

noncomputable section

open _root_.AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open scoped TensorProduct Padic

set_option autoImplicit false

namespace Langlands.Shimura.PEL.HarrisKottwitz

open NumberField IsLocalRing Langlands.AbelianScheme Langlands.AbelianScheme.Tate
open Langlands.AlgebraicGeometry.FiniteEtale Langlands.GaloisRepresentation
open Langlands.Cohomology.EtaleSmoothProperInertia

/-- An abelian scheme at a geometric point of the local closure comes from
an abelian scheme with good reduction over a finite extension of the completion. -/
def HasFiniteLocalGoodReduction {F : Type} [Field F] [NumberField F]
    (v : Global.FinitePlace F) {S : Scheme.{0}}
    (s : Spec (.of (AlgebraicClosure (Global.FiniteCompletion F v))) ⟶ S)
    (B : AbelianScheme S) : Prop :=
  let Fv := Global.FiniteCompletion F v
  let Ω := AlgebraicClosure Fv
  let O := v.valuationSubringAtPrime F
  let OΩ := Cohomology.EtaleSmoothProperInertia.localClosureIntegers v
  ∃ (L : Type) (_ : Field L) (_ : Algebra Fv L) (_ : FiniteDimensional Fv L)
    (i : L →ₐ[Fv] Ω) (f : Spec (.of L) ⟶ S),
    Spec.map (CommRingCat.ofHom i.toRingHom) ≫ f = s ∧
    ∃ (R : Type) (_ : CommRing R) (_ : IsLocalRing R) (_ : Algebra R L) (_ : Algebra O R)
      (_ : IsLocalHom (algebraMap O R)) (r : R →+* OΩ) (_ : IsLocalHom r)
      (_ : Fintype (ResidueField R)),
      (OΩ).subtype.comp r = i.toRingHom.comp (algebraMap R L) ∧
      r.comp (algebraMap O R) = valuationSubringToLocalClosureIntegers v ∧
      ∃ (G : AbelianScheme (Spec (.of R))),
        Nonempty ((AbelianScheme.baseChange f).obj B ≅
          (AbelianScheme.baseChange (Spec.algebraMap R L)).obj G)

end Langlands.Shimura.PEL.HarrisKottwitz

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

open Langlands.Shimura.PEL.HarrisKottwitz Langlands.GaloisRepresentation
open Langlands.Global AdelicFunctoriality Langlands.AbelianScheme.Tate IsLocalRing
open Langlands.TateTwist.Divisibility (primePowerIndex)

variable (v : Global.FinitePlace F)

local notation "Fv" => FiniteCompletion F v
local notation "Ω" => AlgebraicClosure Fv
local notation "O" => v.valuationSubringAtPrime F
local notation "sp[" f "]" => Spec.map (CommRingCat.ofHom f)
local notation "β" => sp[(algebraMap Fv Ω).comp (FinitePlace.embedding v)]

variable {j : ℕ} (s : Spec (.of Ω) ⟶ (B).obj.left)
    (hs : s ≫ (B).obj.hom = β)
    (hσ : sp[(geometricFrobeniusLift v ^ j).toRingHom] ≫ s = s)

local notation "σ" => localGaloisSpecIso v (geometricFrobeniusLift v ^ j)
local notation "cΩ" => _root_.ConnectedComponents.mk (Classical.arbitrary (Spec (.of Ω)))
local notation "c" => componentMap s cΩ
local notation "X" => componentCMBase D C preservation composition unitCoherence
  associativity comparison symmetry stability square universality B c
local notation "f" => cmHarrisPointComponentMap D C preservation composition unitCoherence
  associativity comparison symmetry stability square universality s hs
local notation "jf" => (HarrisGeometricPoint.identity Ω).comp (f).hom.left
local notation "admissible" Y:max => componentwiseAdmissibleCMBase_of_relativeDual D C
  preservation composition unitCoherence associativity comparison symmetry stability square
  universality existence geometry Y
local notation "b" => cmHarrisComponentInclusion D C preservation composition unitCoherence
  associativity comparison symmetry stability square universality B c (admissible (X).obj)
local notation "repr" => cmHarrisFramedRepresentative D C preservation composition unitCoherence
  associativity comparison symmetry stability square universality dualityNaturality
  polarizationStability compatibility h htor chosen U (admissible (X).obj) jf b
local notation "Bη" => (repr).1.1.actionObj.abelianScheme
local notation "ell" => (Rat.HeightOneSpectrum.primesEquiv p).val

set_option maxHeartbeats 8000000 in
/-- At the generic point of a local lift, a good model of the framed abelian
scheme gives the required Weil weights for the coefficient operator. -/
theorem cmHarrisCoefficientPoint_hasWeilEigenvalues_of_localGoodReduction
    {w : ℤ} (hw : ρ.HasRationalScalarWeight w) (hj : 0 < j)
    (hp : (ell : ResidueField O) ≠ 0)
    (hgood : letI := auxiliaryStarRing D C; HasFiniteLocalGoodReduction v (jf).hom Bη)
    (lam : FinitePlacesAbove K p) (ι : FiniteCompletion K lam.1 →+* ℂ) :
    letI := harrisCoefficientComponentAlgebra K p lam
    letI := ι.toAlgebra
    ∀ z : ℂ, Module.End.HasEigenvalue
      ((genericPointFrobeniusOperator v system s (geometricFrobeniusLift v ^ j) hσ
        (FiniteCompletion K lam.1)).baseChange ℂ) z →
      Cohomology.Weights.IsWeilNumber (residueCardinality v ^ j) w z := by
  let := auxiliaryStarRing D C
  let := harrisCoefficientComponentAlgebra K p lam
  let := ι.toAlgebra
  obtain ⟨L', _, _, _, i, t, ht, R, _, _, _, _, _, r, _, _, hr, hrO, G, ⟨e⟩⟩ := hgood
  have hpR : (ell : ResidueField R) ≠ 0 := by
    intro hzero
    apply hp
    exact (ResidueField.map (algebraMap O R)).injective (by simpa only [map_natCast, map_zero] using hzero)
  have hjf : (σ).hom ≫ (jf).hom = (jf).hom := by
    change (σ).hom ≫ (𝟙 _ ≫ (f).hom.left) = 𝟙 _ ≫ (f).hom.left
    simpa only [Category.id_comp] using
      (cmHarrisPointComponentMap_fixed D C preservation composition unitCoherence
        associativity comparison symmetry stability square universality s hs (σ).hom hσ)
  let : Fact (Nat.Prime ell) := ⟨(Rat.HeightOneSpectrum.primesEquiv p).property⟩
  have hu (k : ℕ) : IsUnit ((ell ^ k : ℕ) : Γ((X).obj.left, ⊤)) :=
    (X).property.torsionUnits (primePowerIndex (fun _ => True) ell (fun _ => trivial) k)
  have hT := tateFrobeniusPowerComparison_of_localGoodReduction v Bη i t ht r hr hrO G e hpR hu hj hjf
  have hQ : 0 < residueCardinality v ^ j :=
    pow_pos (Nat.zero_lt_one.trans (NumberField.HeightOneSpectrum.one_lt_absNorm v)) j
  exact cmHarrisCoefficientPoint_hasWeilEigenvalues D C preservation composition unitCoherence
    associativity comparison symmetry stability square universality dualityNaturality
    polarizationStability compatibility h htor q U ρ p existence geometry hRigid
    s hs σ hσ lam hw hQ hT ι

end Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel
