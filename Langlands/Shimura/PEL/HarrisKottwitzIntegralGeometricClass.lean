import Langlands.Shimura.PEL.HarrisKottwitzIntegralProductOrbit
import Langlands.Shimura.PEL.HarrisTaylorCMPolarizedGeometricFamilies
import Langlands.Shimura.PEL.HarrisTaylorCMCentralTrace

/-!
# The rational geometric class of an integral Harris tuple
-/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped NumberField

set_option autoImplicit false
set_option quotPrecheck false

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
    (X : HarrisKottwitzPrimeLocalTuple Dat P b) (u : PolarizationNumerator X)
    {h : RationalProfiniteIntegerAdeleComparison}
    (hAway : PrimeToRationalProfiniteIntegerAdeleComparison h p)
    (compatibility : RelativeFiniteWeilTransitionStatement.{0})
    {U : TameLevel D p} (η : X.AwayLevel hAway compatibility U)
    (additivity : PositivePairAdditivity D C P.preservation P.composition P.unitCoherence
      P.associativity P.comparison P.symmetry P.stability P.square P.universality (S := S))
    (hb : b = s ≫ primeLocalGenericMap K p)

local notation "sCM" => s ≫ cmConjugationBaseMap E K
local notation "reflexStructure" => D.harrisTaylorReflexStructure C sCM
local notation "hΦ" => isCMSection_harrisCMSection E (algebraMap L K) τ₀
local notation "lev" => Kp.productLevelFunctor.obj U
local notation "hu" => cmBaseTorsionUnit s
local notation "obj" => X.toGenericPolarizedAction s (inferInstance : Nonempty S) u
local notation "Data[" a "]" => HarrisLevelData D C P.preservation P.composition P.unitCoherence
  P.associativity P.comparison P.symmetry P.stability P.square P.universality compatibility
  h (a).hom (a).finiteFibers torsionFiniteEtale hu lev
local notation "Good" => PositiveObjectCondition D C hΦ P.preservation P.composition
  P.unitCoherence P.associativity P.comparison P.symmetry P.stability P.square P.universality
  reflexStructure
local notation "Num" => HarrisNumericalWeilLevel.NumericalObjectCondition D C P.preservation
  P.composition P.unitCoherence P.associativity P.comparison P.symmetry P.stability P.square
  P.universality L sCM

/-- The rational representative of the integral tuple, with the fixed
product-level orbit at the specified point. -/
def integralProductRepresentativeAt (a : HarrisGeometricPoint S) : Data[a] :=
  ⟨obj, integralProductOrbit Kp s X u hAway compatibility η a⟩

local notation "rep[" a "]" => integralProductRepresentativeAt Kp s X u hAway compatibility η a

include hb in
/-- The rational representative satisfies the Harris determinant after
the change to the CM-conjugate base convention. -/
theorem integralProductRepresentativeAt_condition (a : HarrisGeometricPoint S) :
    Good (rep[a]).1 :=
  X.toGenericPolarizedAction_condition s (inferInstance : Nonempty S) hb u

omit [QuasiSeparatedSpace S] [IsLocallyNoetherian S] hμfin hμet in
include hb in
/-- The normalized rational Lie determinant together with the tuple's dimension
implies the Harris numerical test. -/
theorem toGenericPolarizedAction_numerical : Num obj := by
  have hg : Good obj := X.toGenericPolarizedAction_condition s (inferInstance : Nonempty S) hb u
  have hd := (D.harrisTaylorCMRationalLieDeterminantCondition_iff C sCM
    X.abelian X.rationalAction).mpr hg
  exact ((D.harrisTaylorCMDeterminantDimensionCondition_iff C sCM X.abelian
    X.rationalAction).mp ⟨hd, X.dimension⟩).2

local notation "tower[" a "]" => geometricClassTower D C P.preservation P.composition
  P.unitCoherence P.associativity P.comparison P.symmetry P.stability P.square P.universality
  sCM compatibility h torsionFiniteEtale hu additivity a
local notation "classOf[" a "]" => HarrisNumericalWeilLevel.classOf D C hΦ P.preservation
  P.composition P.unitCoherence P.associativity P.comparison P.symmetry P.stability
  P.square P.universality reflexStructure compatibility h (a).hom (a).finiteFibers
  torsionFiniteEtale hu additivity L sCM

include hb in
/-- The geometric comparison sends the integral tuple to its normalized
rational Harris class at the product level. -/
def integralProductClassAt (a : HarrisGeometricPoint S) : (tower[a]).obj lev :=
  classOf[a] (rep[a]) (integralProductRepresentativeAt_condition Kp s X u hAway compatibility η hb a)
    (X.toGenericPolarizedAction_numerical s u hb)

local notation "cls[" a "]" => integralProductClassAt Kp s X u hAway compatibility η additivity hb a
local notation "moveRep" => HarrisTaylorLieWeilLevel.pointMapRepresentative D C P.preservation
  P.composition P.unitCoherence P.associativity P.comparison P.symmetry P.stability
  P.square P.universality compatibility h torsionFiniteEtale hu
local notation "moveClass" => classPointMap D C P.preservation P.composition P.unitCoherence
  P.associativity P.comparison P.symmetry P.stability P.square P.universality sCM compatibility h
  torsionFiniteEtale hu additivity

omit [IsCMField K] in
set_option maxHeartbeats 850000 in
/-- The representative at another point is obtained by changing its level orbit
by the actual finite étale path. -/
theorem integralProductRepresentativeAt_path {a a' : HarrisGeometricPoint S}
    (e : fiberFunctor a.hom a.finiteFibers ≅ fiberFunctor a'.hom a'.finiteFibers) :
    moveRep e lev (rep[a]) = rep[a'] := by
  have he := integralProductOrbit_path Kp s X u hAway compatibility η e
  exact congrArg (fun q => (⟨obj, q⟩ : Data[a'])) he

set_option maxHeartbeats 850000 in
/-- Point comparison identifies the two normalized rational classes. -/
theorem integralProductClassAt_path {a a' : HarrisGeometricPoint S}
    (e : fiberFunctor a.hom a.finiteFibers ≅ fiberFunctor a'.hom a'.finiteFibers) :
    moveClass e lev (cls[a]) = cls[a'] := by
  let := auxiliaryStarRing D C
  let c (q : (PolarizedWeilLevel.levelTower P.preservation P.composition P.unitCoherence
      P.associativity P.comparison P.symmetry P.stability P.square P.universality compatibility
      h A (D.harrisHodgePELForm C) a'.hom a'.finiteFibers torsionFiniteEtale hu obj).obj
      ((hodgeLevelFunctor D C).obj lev)) :=
    classOf[a'] ⟨obj, q⟩ (X.toGenericPolarizedAction_condition s inferInstance hb u)
      (X.toGenericPolarizedAction_numerical s u hb)
  exact congrArg c (integralProductOrbit_path Kp s X u hAway compatibility η e)

local notation "family" => CompatibleGeometricFamily D C P.preservation P.composition
  P.unitCoherence P.associativity P.comparison P.symmetry P.stability P.square P.universality
  sCM compatibility h torsionFiniteEtale hu additivity lev
set_option maxHeartbeats 850000 in
/-- These rational classes form an unpointed geometric family. -/
def integralProductFamily : family :=
  ⟨fun a => cls[a], by
    intro a a'
    let e := Classical.choice (geometricPathExists a.hom a'.hom a.finiteFibers a'.finiteFibers)
    have he := classGeometricPointTowerIso_eq_path D C P.preservation P.composition
      P.unitCoherence P.associativity P.comparison P.symmetry P.stability P.square P.universality
      sCM compatibility h torsionFiniteEtale hu additivity e
    exact (congrArg (fun k : tower[a] ≅ tower[a'] => k.hom.app lev (cls[a])) he).trans
      (integralProductClassAt_path Kp s X u hAway compatibility η additivity hb e)⟩

end Langlands.Shimura.CentralSimpleUnitaryData.HarrisKottwitzPrimeLocalTuple
