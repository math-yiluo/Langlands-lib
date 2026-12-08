import Langlands.Shimura.PEL.HarrisKottwitzIntegralClassEquiv

/-! # Naturality of the generic Harris comparison in the tame level -/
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
    {h : RationalProfiniteIntegerAdeleComparison}
    (hAway : PrimeToRationalProfiniteIntegerAdeleComparison h p)
    (compatibility : RelativeFiniteWeilTransitionStatement.{0})
    (additivity : PositivePairAdditivity D C P.preservation P.composition P.unitCoherence
      P.associativity P.comparison P.symmetry P.stability P.square P.universality (S := S))
    (hb : b = s ≫ primeLocalGenericMap K p)

local notation "sCM" => s ≫ cmConjugationBaseMap E K
local notation "hu" => cmBaseTorsionUnit s
local notation "ψ" => D.harrisHodgePELForm C
local notation "lev[" U "]" => Kp.productLevelFunctor.obj U
local notation "alev[" U "]" => (hodgeLevelFunctor D C).obj (lev[U])
local notation "levelArrow[" g "]" => (hodgeLevelFunctor D C).map (Kp.productLevelFunctor.map g)
local notation "integralTower" => WithAwayLevel.connectedClassTower (Dat := Dat) (P := P)
  (s := b) (hAway := hAway) (compatibility := compatibility)
local notation "familyTower" => compatibleGeometricFamilyTower D C P.preservation P.composition
  P.unitCoherence P.associativity P.comparison P.symmetry P.stability P.square P.universality
  sCM compatibility h torsionFiniteEtale hu additivity

section Orbit

variable (X : HarrisKottwitzPrimeLocalTuple Dat P b) (u : PolarizationNumerator X)
    {U V : TameLevel D p} (g : U ⟶ V) (η : X.AwayLevel hAway compatibility U)
    (a : HarrisGeometricPoint S)

local notation "T" => Over.mk a.hom
local notation "B" => X.abelian
local notation "W" => X.dualWitness
local notation "i" => X.rationalAction
local notation "obj" => X.toGenericPolarizedAction s (inferInstance : Nonempty S) u
local notation "G" => ScalarExtensionSimilitudePoints A A (FiniteAdeles ℚ) ψ
local notation "F" => Tate.WeilAdelicFrame P.preservation P.composition P.unitCoherence
  P.associativity P.comparison P.symmetry P.stability (W).hasDual (W).geometry
  (W).inverseBundle (W).evaluation compatibility u.numerator h i A ψ a.hom
local notation "rightAct" => Tate.weilAdelicFrameRightAction P.preservation P.composition
  P.unitCoherence P.associativity P.comparison P.symmetry P.stability (W).hasDual (W).geometry
  (W).inverseBundle (W).evaluation compatibility u.numerator h i A ψ a.hom
local notation "rationalLevels" => PolarizedWeilLevel.levelTower P.preservation P.composition
  P.unitCoherence P.associativity P.comparison P.symmetry P.stability P.square P.universality
  compatibility h A ψ a.hom a.finiteFibers torsionFiniteEtale hu obj
local notation "raw[" U "]" => productOrbitLocalData D C p Kp U hAway P W u.numerator
  compatibility i a.hom

set_option maxHeartbeats 1500000 in
/-- The full product-level orbit of the translated integral level agrees
with the actual rational right translation. -/
theorem integralProductOrbit_translate :
    letI := auxiliaryStarRing D C
    (rationalLevels).map (levelArrow[g]) (integralProductOrbit Kp s X u hAway compatibility η a) =
      integralProductOrbit Kp s X u hAway compatibility (η.translate g) a := by
  let := auxiliaryStarRing D C
  let : MulAction Gᵐᵒᵖ F := rightAct
  let l := integralProductOrbit Kp s X u hAway compatibility η a
  let l' := (rationalLevels).map (levelArrow[g]) l
  let f : F := Quotient.out l.1
  let k := levelArrow[g]
  let f' : F := MulOpposite.op k.element • f
  have hf : l.1 = RightOrbit.mk (alev[U]).subgroup f := (Quotient.out_eq l.1).symm
  have hf' : l'.1 = RightOrbit.mk (alev[V]).subgroup f' := by
    change RightOrbit.translate k.element k.respects l.1 = _
    rw [hf]
    rfl
  have hdata := fullFrameLocalData_translate D C p hAway P.preservation P.composition
    P.unitCoherence P.associativity P.comparison P.symmetry P.stability (W).hasDual (W).geometry
    (W).inverseBundle (W).evaluation compatibility T (homToHom0 u.numerator) i Kp g f f'
    (by intro z; rfl)
  have h : (raw[V]) l'.1 = (((raw[U]) l.1).1, TameOrbit.translate g ((raw[U]) l.1).2) := by
    rw [hf', hf]
    exact hdata
  apply productInvariantOrbitLocalData_injective Kp (P := P) hAway compatibility a
    torsionFiniteEtale hu obj V
  have hU := integralProductOrbit_localData Kp s X u hAway compatibility η a
  have hV := integralProductOrbit_localData Kp s X u hAway compatibility (η.translate g) a
  let move (d : Set (Tate.PrimeAdic.Rational B T p) × TameOrbit U (X.AwayTate a)) :=
    (d.1, TameOrbit.translate g d.2)
  exact h.trans ((congrArg move hU).trans hV.symm)

end Orbit

set_option maxHeartbeats 1700000 in
/-- The connected generic comparison is natural for all tame transporters. -/
def integralGenericLevelIso
    (hBase : AdmissibleCMBase D C P.preservation P.composition P.unitCoherence
      P.associativity P.comparison P.symmetry P.stability P.square P.universality (Over.mk sCM)) :
    integralTower ≅ Kp.productLevelFunctor ⋙ familyTower :=
  NatIso.ofComponents (fun U => (integralGenericClassEquiv (P := P) Kp s hAway compatibility U
    additivity hb hBase).toIso) (by
    intro U V g
    ext x
    induction x using Quotient.inductionOn with
    | _ x =>
      apply Subtype.ext
      funext a
      let := auxiliaryStarRing D C
      let u := x.tuple.polarizationNumerator
      let X := x.tuple
      let good := integralProductRepresentativeAt_condition Kp s X u hAway compatibility x.level hb a
      let num := X.toGenericPolarizedAction_numerical s u hb
      let hΦ := isCMSection_harrisCMSection E (algebraMap L K) τ₀
      let bReflex := D.harrisTaylorReflexStructure C sCM
      let classOf := HarrisNumericalWeilLevel.classOf D C hΦ P.preservation
        P.composition P.unitCoherence P.associativity P.comparison P.symmetry P.stability
        P.square P.universality bReflex compatibility h a.hom a.finiteFibers
        torsionFiniteEtale hu additivity L sCM (U := lev[V])
      let r := integralProductRepresentativeAt Kp s X u hAway compatibility x.level a
      let r' := integralProductRepresentativeAt Kp s X u hAway compatibility (x.level.translate g) a
      let translate := HarrisNumericalWeilLevel.mapRepresentative D C P.preservation
        P.composition P.unitCoherence P.associativity P.comparison P.symmetry P.stability
        P.square P.universality compatibility h a.hom a.finiteFibers torsionFiniteEtale hu
        (Kp.productLevelFunctor.map g)
      change classOf r' good num = classOf (translate r) good num
      exact congrArg (fun l => classOf ⟨r.1, l⟩ good num)
        (integralProductOrbit_translate Kp s hAway compatibility X u g x.level a).symm)

end Langlands.Shimura.CentralSimpleUnitaryData.HarrisKottwitzPrimeLocalTuple
