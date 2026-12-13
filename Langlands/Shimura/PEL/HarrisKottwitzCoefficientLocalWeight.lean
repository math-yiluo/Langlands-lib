import Langlands.Shimura.PEL.HarrisKottwitzLocalSemistableFiltration
import Langlands.Shimura.PEL.HarrisKottwitzCoefficientPurityReduction
import Langlands.Shimura.PEL.HarrisKottwitzCoefficientFilteredWeight
import Langlands.AbelianScheme.Tate.TwistPointExponent

/-! # Weights of unramified Harris coefficient sections -/
noncomputable section

open _root_.AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open scoped TensorProduct Padic

set_option autoImplicit false
open scoped Valued
open Langlands.LocalGalois

namespace Langlands.AbelianScheme.Tate

/-- The uniform filtration gives the filtered comparison for each complex embedding. -/
theorem HasUniformTateFiltration.filteredComparison {M V : Type} [Field M] [Algebra M ℂ]
    [AddCommGroup V] [Module M V] {T H : Module.End M V} {Q : ℕ}
    (h : HasUniformTateFiltration T H Q) : HasFilteredTateComparison T H Q := by
  obtain ⟨Y, D, _, _, _, _, d, U, e, i, hd, he, hw⟩ := h
  exact ⟨Y, D, inferInstance, inferInstance, inferInstance, inferInstance, d, U, e, i, hd, he,
    by simpa only [pow_one] using hw 1 Nat.one_pos⟩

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

open Langlands.GaloisRepresentation

/-- Weight of the generic point operator at a specified Frobenius power
and complex embedding of the coefficient field. -/
def HasGenericPointWeilWeight {F : Type} [Field F] [NumberField F]
    (v : Global.FinitePlace F) {R : Type} [CommRing R] {Y : Scheme.{0}}
    (D : ℕᵒᵖ ⥤ ModuleSheaf Y R)
    (x : Spec (.of (AlgebraicClosure (Global.FiniteCompletion F v))) ⟶ Y)
    (j : ℕ) (hx : Spec.map (CommRingCat.ofHom (geometricFrobeniusLift v ^ j).toRingHom) ≫ x = x)
    {M : Type} [Field M] [Algebra R M] (ι : M →+* ℂ) (w : ℤ) : Prop :=
  letI := ι.toAlgebra
  ∀ z : ℂ, Module.End.HasEigenvalue
    ((genericPointFrobeniusOperator v D x (geometricFrobeniusLift v ^ j) hx M).baseChange ℂ) z →
    Cohomology.Weights.IsWeilNumber (residueCardinality v ^ j) w z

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

include hs in
set_option maxHeartbeats 10500000 in
/-- At a point fixed by a positive Frobenius power with unramified coefficient
sections, the coefficient eigenvalues have the prescribed weight. -/
theorem cmHarrisCoefficientPoint_hasWeilEigenvalues_of_unramified
    {w : ℤ} (hw : ρ.HasRationalScalarWeight w) (hj : 0 < j)
    (hp : (ell : ResidueField O) ≠ 0)
    (hunr : HasUnramifiedPointSections v system s)
    (lam : FinitePlacesAbove K p) (ι : FiniteCompletion K lam.1 →+* ℂ) :
    letI := harrisCoefficientComponentAlgebra K p lam
    HasGenericPointWeilWeight v system s j hσ ι w := by
  let := auxiliaryStarRing D C
  let := harrisCoefficientComponentAlgebra K p lam
  let := ι.toAlgebra
  have hjf : (σ).hom ≫ (jf).hom = (jf).hom := by
    change (σ).hom ≫ (𝟙 _ ≫ (f).hom.left) = 𝟙 _ ≫ (f).hom.left
    simpa only [Category.id_comp] using
      (cmHarrisPointComponentMap_fixed D C preservation composition unitCoherence
        associativity comparison symmetry stability square universality s hs (σ).hom hσ)
  let : Fact (Nat.Prime ell) := ⟨(Rat.HeightOneSpectrum.primesEquiv p).property⟩
  have hu (k : ℕ) : IsUnit ((ell ^ k : ℕ) : Γ((X).obj.left, ⊤)) :=
    (X).property.torsionUnits (primePowerIndex (fun _ => True) ell (fun _ => trivial) k)
  have hsm : Smooth (B).obj.hom := ((chosen) U).smooth
  have hft : LocallyOfFiniteType (X).obj.hom := by
    change LocallyOfFiniteType (componentι (B).obj.left c ≫ (B).obj.hom)
    infer_instance
  have hbase : (jf).hom ≫ (X).obj.hom = β := by
    change (𝟙 _ ≫ (f).hom.left) ≫ (X).obj.hom = β
    rw [Category.id_comp, Over.w]
    rfl
  have hB := hasLocalSemistablePoint (K := Fv) («Ω» := Ω) (X).obj.hom (FinitePlace.embedding v) (jf).hom hbase Bη
  obtain ⟨g, hg, hT⟩ := hasLocalPointFiltration_of_semistable v (jf).hom (jf).finiteFibers
    Bη ell hu hp hB hj hjf
  obtain ⟨hfix, htriv⟩ := hunr g hg
  let a := localGaloisSpecIso v g
  have ha : a.hom ≫ (jf).hom = (jf).hom := by
    change a.hom ≫ (𝟙 _ ≫ (f).hom.left) = 𝟙 _ ≫ (f).hom.left
    simpa only [Category.id_comp] using
      (cmHarrisPointComponentMap_fixed D C preservation composition unitCoherence
        associativity comparison symmetry stability square universality s hs a.hom hfix)
  have hpΩ : IsUnit (ell : extensionIntegers Fv Ω) := by
    simpa using (isUnit_baseIntegers_of_residue v hp).map
      (algebraMap (baseIntegers Fv) (extensionIntegers Fv Ω))
  have hres (z : LocalResidueClosure v) : localResidueAction v g⁻¹ z = z ^ 1 := by
    rw [show localResidueAction v g⁻¹ = 1 from (localInertia v).inv_mem hg, pow_one]
    rfl
  have he := TateTwist.Geometry.hasTwistExponent_of_inv_residueHom («Ω» := Ω) (jf).hom (jf).finiteFibers
    ell Fv hpΩ (a := σ) hjf (geometricFrobeniusLift v ^ j)⁻¹ rfl _
    (localResidueAction_geometricFrobeniusLift_pow_inv_apply v j)
  have he' := TateTwist.Geometry.hasTwistExponent_of_inv_residueHom («Ω» := Ω) (jf).hom (jf).finiteFibers
    ell Fv hpΩ (a := a) ha g⁻¹ rfl 1 hres
  have hQ : 1 < residueCardinality v ^ j :=
    one_lt_pow₀ (NumberField.HeightOneSpectrum.one_lt_absNorm v) hj.ne'
  exact cmHarrisCoefficientPoint_hasWeilEigenvalues_of_filtered D C preservation composition
    unitCoherence associativity comparison symmetry stability square universality dualityNaturality
    polarizationStability compatibility h htor q U ρ p existence geometry hRigid
    s hs σ hσ lam a hfix hw hQ he he' htriv
    (fun {_} => HasUniformTateFiltration.filteredComparison (hT ha)) ι

end Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel
