import Langlands.Shimura.PEL.HarrisKottwitzIntegralClassInjectivity
import Langlands.Shimura.PEL.HarrisKottwitzMarkedProductClass
import Langlands.Shimura.PEL.HarrisKottwitzOrbitLatticeRealization
import Langlands.Shimura.PEL.HarrisKottwitzSplitFrameIsogeny
import Langlands.Shimura.PEL.HarrisTaylorCMIsogenyModel
import Langlands.Shimura.PEL.HarrisWeilFrameOrbitComparisons

/-! # The connected generic comparison of Harris classes -/
noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped NumberField

set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Langlands.Shimura.CentralSimpleUnitaryData.HarrisKottwitzPrimeLocalTuple

open NumberField Global Langlands.AbelianScheme Langlands.AbelianScheme.PolarizedFiniteLevel
open Langlands.AlgebraicGeometry.Picard Langlands.AlgebraicGeometry.FiniteEtale
open Langlands.Shimura.PEL HarrisPolarizedWeilLevel HarrisTaylorCMWeilLevel
open GroupScheme.Tate (Index)

variable {E K A : Type}
    [Field E] [NumberField E] [IsTotallyReal E]
    [Field K] [NumberField K] [IsTotallyComplex K] [IsCMField K]
    [Algebra E K] [Algebra.IsQuadraticExtension E K]
    [Ring A] [Algebra E A] [Algebra K A] [IsScalarTower E K A]
    [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ K A]
    {n : ℕ} {D : CentralSimpleUnitaryData E K A n}
    {L : Type} [Field L] [NumberField L] [IsCMField L] [Algebra.IsQuadraticExtension ℚ L]
    [Algebra L K] {τ₀ : L →+* ℂ}
    {C : HarrisSignatureCharts D.toSecondKindInvolution n
      (harrisCMSection E (algebraMap L K) τ₀)}
    {p : ℕ} [Fact p.Prime] {Dat : HarrisKottwitzPrimeLocalDatum D C p}
    {P : Prerequisites.{0}} {S : Scheme.{0}} [QuasiSeparatedSpace S] [IsLocallyNoetherian S]
    [ConnectedSpace S]
    [hμfin : ∀ k : Index (fun _ => True), IsFinite (GroupScheme.mu S k.val).X.hom]
    [hμet : ∀ k : Index (fun _ => True), Etale (GroupScheme.mu S k.val).X.hom]
    {b : S ⟶ Spec (.of (PrimeLocalRingOfIntegers K p))}
    (Kp : PrimeLocalHyperspecialLevel D C p Dat) (s : S ⟶ Spec (.of K))
    {h : RationalProfiniteIntegerAdeleComparison}
    (hAway : PrimeToRationalProfiniteIntegerAdeleComparison h p)
    (compatibility : RelativeFiniteWeilTransitionStatement.{0}) (U : TameLevel D p)
    (additivity : PositivePairAdditivity D C P.preservation P.composition P.unitCoherence
      P.associativity P.comparison P.symmetry P.stability P.square P.universality (S := S))
    (hb : b = s ≫ primeLocalGenericMap K p)

local notation "sCM" => s ≫ cmConjugationBaseMap E K
local notation "reflexStructure" => D.harrisTaylorReflexStructure C sCM
local notation "hΦ" => isCMSection_harrisCMSection E (algebraMap L K) τ₀
local notation "lev" => Kp.productLevelFunctor.obj U
local notation "hu" => cmBaseTorsionUnit s
local notation "Reps" => WithAwayLevel (Dat := Dat) (P := P) (s := b) hAway compatibility U
local notation "Classes" => WithAwayLevel.Classes (Dat := Dat) (P := P) (s := b)
  (hAway := hAway) (compatibility := compatibility) U
local notation "family" => CompatibleGeometricFamily D C P.preservation P.composition
  P.unitCoherence P.associativity P.comparison P.symmetry P.stability P.square P.universality
  sCM compatibility h torsionFiniteEtale hu additivity lev

local notation "Bases" => AdmissibleCMBaseCategory D C P.preservation P.composition
  P.unitCoherence P.associativity P.comparison P.symmetry P.stability P.square P.universality
local notation "ψ" => D.harrisHodgePELForm C
local notation "G" => ScalarExtensionSimilitudePoints A A (FiniteAdeles ℚ) ψ
local notation "LevelSub" => ((hodgeLevelFunctor D C).obj lev).subgroup
local notation "classOf[" a "]" => HarrisNumericalWeilLevel.classOf D C hΦ P.preservation
  P.composition P.unitCoherence P.associativity P.comparison P.symmetry P.stability
  P.square P.universality reflexStructure compatibility h (a).hom (a).finiteFibers
  torsionFiniteEtale hu additivity L sCM
local notation "evaluation[" a "]" => geometricFamilyEvaluationEquiv D C P.preservation
  P.composition P.unitCoherence P.associativity P.comparison P.symmetry P.stability
  P.square P.universality sCM compatibility h torsionFiniteEtale hu additivity a lev
local notation "levelIso[" a "]" => PolarizedWeilLevel.levelIso P.preservation P.composition
  P.unitCoherence P.associativity P.comparison P.symmetry P.stability P.square P.universality
  compatibility h A ψ (a).hom (a).finiteFibers torsionFiniteEtale hu additivity
local notation "witness[" x "]" => DualWitness.mk (x).hasDual (x).geometry (x).inversePoincare (x).evaluation

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 2400 in
/-- Realizing the prime Tate lattice of a rational product orbit gives an
integral tuple with that rational image. -/
theorem integralGenericClassMap_surjective
    (hBase : AdmissibleCMBase D C P.preservation P.composition P.unitCoherence
      P.associativity P.comparison P.symmetry P.stability P.square P.universality (Over.mk sCM)) :
    Function.Surjective (integralGenericClassMap (P := P) Kp s hAway compatibility U additivity hb) := by
  let := auxiliaryStarRing D C
  let base : Bases := ⟨Over.mk sCM, hBase⟩
  intro familyClass
  let a := HarrisGeometricPoint.ofResidue S (Classical.arbitrary S)
  let r : K →+* a.Ω := ((Scheme.ΓSpecIso (.of K)).inv ≫ (a.hom ≫ s).appTop ≫
    (Scheme.ΓSpecIso (.of a.Ω)).hom).hom
  let : CharZero a.Ω := charZero_of_injective_ringHom r.injective
  obtain ⟨x, hgood, hnum, hx⟩ :=
    HarrisNumericalWeilLevel.classOf_surjective D C hΦ P.preservation P.composition
      P.unitCoherence P.associativity P.comparison P.symmetry P.stability P.square P.universality
      reflexStructure compatibility h a.hom a.finiteFibers torsionFiniteEtale hu additivity L sCM
      (familyClass.1 a)
  let X := x.1
  let B := X.actionObj.abelianScheme
  let W : DualWitness B := witness[X]
  let μ : B ⟶ W.dual P := X.polarization
  let i := X.actionObj.action
  let F := HarrisWeilFrame D C P compatibility h (Z := base) X a
  let : MulAction Gᵐᵒᵖ F := Tate.weilAdelicFrameRightAction P.preservation P.composition
    P.unitCoherence P.associativity P.comparison P.symmetry P.stability W.hasDual W.geometry
    W.inverseBundle W.evaluation compatibility μ h i A ψ a.hom
  let f : F := Quotient.out x.2.1
  have hf : x.2.1 = harrisWeilFrameOrbitMk D C P compatibility h (Z := base) X lev a f :=
    (Quotient.out_eq x.2.1).symm
  let R := realizeProductOrbitPrimeLattice D C p Kp U hAway P W μ compatibility i a.hom
    a.finiteFibers torsionFiniteEtale hu X.isPolarization f (by
      have he : x.2.1 = RightOrbit.mk LevelSub f := hf
      rw [← he]
      exact x.2.2)
  let Y := cmPolarizedIsogenyModel D C P base X R.abelian R.iso
  let V : DualWitness R.abelian := witness[Y]
  let μ' : R.abelian ⟶ V.dual P := Y.polarization
  let j : A →ₐ[ℚ] End0 R.abelian := Y.actionObj.action
  let e := cmPolarizedIsogenyModelIso D C P base X R.abelian R.iso
  let q := cmPolarizedIsogenyModelMultiplier D C P base X R.abelian R.iso
  have hq := cmPolarizedIsogenyModel_multiple D C P base X R.abelian R.iso
  let l := levelIso[a] X Y ((hodgeLevelFunctor D C).obj lev) q e hq x.2
  let g := harrisWeilFrameIsogeny D C P compatibility h (Z := base) X Y a q e hq f
  have hg := harrisWeilLevelIso_raw_mk D C P compatibility h torsionFiniteEtale
    (Z := base) X Y a q lev e hq x.2 f hf
  have hmark := splitWeilHom0Frame_primeImage_of_realization D C p Dat hAway
    P compatibility W (homToHom0 μ) i a.hom f R V (homToHom0 μ') j g (by
      intro z
      exact harrisWeilFrameIsogeny_apply D C P compatibility h (Z := base) X Y a q e hq f z)
  have hdet := (D.harrisTaylorCMRationalLieDeterminantCondition_iff C sCM B i).mpr hgood
  have hy := (cmPolarizedIsogenyModel_condition_iff D C P base X R.abelian R.iso).mp
    ⟨hdet, hnum.1⟩
  have hgood' := (D.harrisTaylorCMRationalLieDeterminantCondition_iff C sCM R.abelian j).mp hy.1
  have hnum' := ((D.harrisTaylorCMDeterminantDimensionCondition_iff C sCM R.abelian j).mp hy).2
  let result := integralClassOfMarkedProductOrbit (P := P) Kp s hAway compatibility U additivity hb a Y
    l g hg hmark hgood' hnum'
  have hmodel : classOf[a] x hgood hnum = classOf[a] ⟨Y, l⟩ hgood' hnum' :=
    (HarrisNumericalWeilLevel.classOf_eq_iff D C hΦ P.preservation P.composition
      P.unitCoherence P.associativity P.comparison P.symmetry P.stability P.square P.universality
      reflexStructure compatibility h a.hom a.finiteFibers torsionFiniteEtale hu additivity L sCM
      x ⟨Y, l⟩ hgood hgood' hnum hnum').mpr ⟨q, e, hq, rfl⟩
  refine ⟨Quotient.mk _ result.1, (evaluation[a]).injective ?_⟩
  exact result.2.trans (hmodel.symm.trans hx)

/-- The generic comparison is a bijection on connected Harris classes. -/
def integralGenericClassEquiv
    (hBase : AdmissibleCMBase D C P.preservation P.composition P.unitCoherence
      P.associativity P.comparison P.symmetry P.stability P.square P.universality (Over.mk sCM)) :
    Classes ≃ family :=
  Equiv.ofBijective (integralGenericClassMap (P := P) Kp s hAway compatibility U additivity hb)
    ⟨(integralGenericClassEmbedding (P := P) Kp s hAway compatibility U additivity hb).injective,
      integralGenericClassMap_surjective (P := P) Kp s hAway compatibility U additivity hb hBase⟩

end Langlands.Shimura.CentralSimpleUnitaryData.HarrisKottwitzPrimeLocalTuple
