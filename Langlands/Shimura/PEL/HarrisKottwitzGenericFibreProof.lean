import Langlands.Shimura.PEL.HarrisKottwitzIntegralLevelNaturality
import Langlands.Shimura.PEL.HarrisKottwitzIntegralBaseNaturality

/-! # The generic-fibre comparison of the integral Harris moduli presheaf -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped NumberField

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 2200
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option quotPrecheck false

namespace Langlands.Shimura.CentralSimpleUnitaryData.HarrisKottwitzPrimeLocalTuple

open NumberField Global Langlands.AbelianScheme Langlands.AbelianScheme.PolarizedFiniteLevel
open Langlands.AlgebraicGeometry.Picard Langlands.AlgebraicGeometry.FiniteEtale
open Langlands.Shimura.PEL HarrisPolarizedWeilLevel HarrisTaylorCMWeilLevel
open Langlands.AlgebraicGeometry (componentι componentMap componentHomTo_ι_assoc)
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
    {P : Prerequisites.{0}} {h : RationalProfiniteIntegerAdeleComparison}
    (Kp : PrimeLocalHyperspecialLevel D C p Dat)
    (hAway : PrimeToRationalProfiniteIntegerAdeleComparison h p)
    (compatibility : RelativeFiniteWeilTransitionStatement.{0})
    (dualityNaturality : DualAbelianBaseChangeNaturalityStatement.{0})

local notation "admissible" => AdmissibleCMBase D C P.preservation P.composition
  P.unitCoherence P.associativity P.comparison P.symmetry P.stability P.square P.universality
local notation "CMBases" => AdmissibleCMBaseCategory D C P.preservation P.composition
  P.unitCoherence P.associativity P.comparison P.symmetry P.stability P.square P.universality
local notation "rationalTower" => unpointedClassTower D C P.preservation P.composition
  P.unitCoherence P.associativity P.comparison P.symmetry P.stability P.square P.universality
  compatibility h torsionFiniteEtale
local notation "rationalPullback" => unpointedClassTowerPullback D C P.preservation P.composition
  P.unitCoherence P.associativity P.comparison P.symmetry P.stability P.square P.universality
  dualityNaturality P.polarizationBaseChange compatibility h torsionFiniteEtale
local notation "integralTower[" baseMap "]" =>
  WithAwayLevel.connectedClassTower (Dat := Dat) (P := P)
    (s := baseMap) (hAway := hAway) (compatibility := compatibility)
local notation "level[" U "]" => Kp.productLevelFunctor.obj U

section Connected

-- Use the restricted structure maps in the two published component towers.
private def alignedLevelIso {S : Scheme.{0}} [IsLocallyNoetherian S] [ConnectedSpace S]
    (s : S ⟶ Spec (.of K)) {sI : S ⟶ Spec (.of (PrimeLocalRingOfIntegers K p))}
    {sR : S ⟶ Spec (.of K)}
    (hsI : sI = s ≫ primeLocalGenericMap K p) (hsR : sR = s ≫ cmConjugationBaseMap E K)
    (hS : admissible (Over.mk sR)) :
    integralTower[sI] ≅ Kp.productLevelFunctor ⋙ rationalTower (⟨Over.mk sR, hS⟩ : CMBases) := by
  letI : QuasiSeparatedSpace S := hS.quasiSeparated
  letI : ∀ k : Index (fun _ => True), IsFinite (GroupScheme.mu S k.val).X.hom := hS.muFinite
  letI : ∀ k : Index (fun _ => True), Etale (GroupScheme.mu S k.val).X.hom := hS.muEtale
  subst sR
  exact integralGenericLevelIso (P := P) Kp s hAway compatibility hS.pairAdditivity hsI hS

private theorem alignedLevelIso_pullback_mk {S T : Scheme.{0}}
    [IsLocallyNoetherian S] [IsLocallyNoetherian T] [ConnectedSpace S] [ConnectedSpace T]
    (s : S ⟶ Spec (.of K)) (t : T ⟶ Spec (.of K))
    {sI : S ⟶ Spec (.of (PrimeLocalRingOfIntegers K p))}
    {tI : T ⟶ Spec (.of (PrimeLocalRingOfIntegers K p))}
    {sR : S ⟶ Spec (.of K)} {tR : T ⟶ Spec (.of K)}
    (hsI : sI = s ≫ primeLocalGenericMap K p) (htI : tI = t ≫ primeLocalGenericMap K p)
    (hsR : sR = s ≫ cmConjugationBaseMap E K) (htR : tR = t ≫ cmConjugationBaseMap E K)
    (hS : admissible (Over.mk sR)) (hT : admissible (Over.mk tR))
    (b : T ⟶ S) (hst : b ≫ s = t) (hbI : b ≫ sI = tI) (hbR : b ≫ sR = tR)
    (U : TameLevel D p)
    (x : WithAwayLevel (Dat := Dat) (P := P) (s := sI) hAway compatibility U) :
    ((alignedLevelIso (P := P) Kp hAway compatibility t htI htR hT).hom.app U)
        (Quotient.mk _ (x.pullbackOver b hbI)) =
      (rationalPullback
        (ObjectProperty.homMk (Over.homMk b hbR) :
          (⟨Over.mk tR, hT⟩ : CMBases) ⟶ (⟨Over.mk sR, hS⟩ : CMBases))).app level[U]
        (((alignedLevelIso (P := P) Kp hAway compatibility s hsI hsR hS).hom.app U)
          (Quotient.mk _ x)) := by
  have : QuasiSeparatedSpace S := hS.quasiSeparated
  have : QuasiSeparatedSpace T := hT.quasiSeparated
  have : ∀ k : Index (fun _ => True), IsFinite (GroupScheme.mu S k.val).X.hom := hS.muFinite
  have : ∀ k : Index (fun _ => True), Etale (GroupScheme.mu S k.val).X.hom := hS.muEtale
  have : ∀ k : Index (fun _ => True), IsFinite (GroupScheme.mu T k.val).X.hom := hT.muFinite
  have : ∀ k : Index (fun _ => True), Etale (GroupScheme.mu T k.val).X.hom := hT.muEtale
  subst sR
  subst tR
  let f : (⟨Over.mk _, hT⟩ : CMBases) ⟶ (⟨Over.mk _, hS⟩ : CMBases) :=
    ObjectProperty.homMk (Over.homMk b hbR)
  let dual := unpointedPullbackDualData D C P.preservation P.composition P.unitCoherence
    P.associativity P.comparison P.symmetry P.stability P.square P.universality f
  exact integralGenericClassMap_pullback_mk (P := P) Kp b s t hst hsI htI hbI hAway
    compatibility dualityNaturality U hS.lieNaturality hS.pairAdditivity hT.pairAdditivity dual x

end Connected

local notation "Bases" => GenericBases D C P
local notation "integralBase" => genericBaseFunctor D C P p
local notation "rationalBase" => cmConjugationBaseFunctor D C P
local notation "integralPresheaf" =>
  (integralBase).op ⋙ WithAwayLevel.classTowerPresheaf Dat P hAway compatibility
local notation "rationalPresheaf" =>
  rationalProductPresheaf D C P dualityNaturality (h := h) compatibility Kp
local notation "rationalComponent" => componentCMBase D C P.preservation P.composition
  P.unitCoherence P.associativity P.comparison P.symmetry P.stability P.square P.universality
local notation "rationalComponentHom" => componentCMBaseHomTo D C P.preservation P.composition
  P.unitCoherence P.associativity P.comparison P.symmetry P.stability P.square P.universality

local notation "componentMapToCM[" X ", " c "]" => componentι (X).obj.left c ≫ (X).obj.hom
local notation "I[" X ", " c "]" => PrimeLocalBases.component ((integralBase).obj X) c
local notation "R[" X ", " c "]" => rationalComponent ((rationalBase).obj X) c

omit [IsCMField K] [IsScalarTower ℚ K A] in
private theorem integralComponentMap_eq (X : Bases) (c : _root_.ConnectedComponents X.obj.left) :
    (I[X, c]).obj.hom = componentMapToCM[X, c] ≫ primeLocalGenericMap K p :=
  (Category.assoc (componentι X.obj.left c) X.obj.hom (primeLocalGenericMap K p)).symm

omit [IsCMField K] [IsScalarTower ℚ K A] in
private theorem rationalComponentMap_eq (X : Bases) (c : _root_.ConnectedComponents X.obj.left) :
    (R[X, c]).obj.hom = componentMapToCM[X, c] ≫ cmConjugationBaseMap E K :=
  (Category.assoc (componentι X.obj.left c) X.obj.hom (cmConjugationBaseMap E K)).symm

private def componentLevelIso (X : Bases) (c : _root_.ConnectedComponents X.obj.left) :
    integralTower[(I[X, c]).obj.hom] ≅ Kp.productLevelFunctor ⋙ rationalTower R[X, c] :=
  alignedLevelIso (P := P) Kp hAway compatibility componentMapToCM[X, c]
    (integralComponentMap_eq (P := P) (p := p) X c) (rationalComponentMap_eq (P := P) X c)
    (R[X, c]).property

private def componentwiseLevelIso (X : Bases) :
    (integralPresheaf).obj (Opposite.op X) ≅ (rationalPresheaf).obj (Opposite.op X) :=
  NatIso.ofComponents (fun U =>
    (Equiv.piCongrRight (fun c : _root_.ConnectedComponents X.obj.left =>
      ((componentLevelIso (P := P) Kp hAway compatibility X c).app U).toEquiv)).toIso)
    (by
      intro U V g
      ext v
      funext c
      exact (componentLevelIso (P := P) Kp hAway compatibility X c).hom.naturality_apply g (v c))

private theorem componentLevelIso_pullback {X Y : Bases} (f : Y ⟶ X)
    (c : _root_.ConnectedComponents Y.obj.left) (d : _root_.ConnectedComponents X.obj.left)
    (e : componentMap f.hom.left c = d) (U : TameLevel D p)
    (q : (integralTower[(I[X, d]).obj.hom]).obj U) :
    ((componentLevelIso (P := P) Kp hAway compatibility Y c).hom.app U)
      ((WithAwayLevel.connectedClassTowerPullback Dat P hAway compatibility
        (PrimeLocalBases.componentHomTo ((integralBase).map f) c d e)).app U q) =
    (rationalPullback (rationalComponentHom ((rationalBase).map f) c d e)).app level[U]
      (((componentLevelIso (P := P) Kp hAway compatibility X d).hom.app U) q) := by
  let fI := PrimeLocalBases.componentHomTo ((integralBase).map f) c d e
  let fR := rationalComponentHom ((rationalBase).map f) c d e
  have hst : fI.hom.left ≫ componentMapToCM[X, d] = componentMapToCM[Y, c] := by
    change Langlands.AlgebraicGeometry.componentHomTo f.hom.left c d e ≫ _ = _
    rw [componentHomTo_ι_assoc, Over.w f.hom]
  induction q using Quotient.inductionOn with
  | _ x =>
    exact alignedLevelIso_pullback_mk (P := P) Kp hAway compatibility dualityNaturality
      componentMapToCM[X, d] componentMapToCM[Y, c]
      (integralComponentMap_eq (P := P) (p := p) X d)
      (integralComponentMap_eq (P := P) (p := p) Y c)
      (rationalComponentMap_eq (P := P) X d) (rationalComponentMap_eq (P := P) Y c)
      (R[X, d]).property (R[Y, c]).property fI.hom.left hst
      (Over.w fI.hom) (Over.w fR.hom) U x

variable (D C) in
/-- Over the generic CM field the integral Harris quadruple presheaf is isomorphic
to the rational Harris presheaf at the prescribed hyperspecial product levels. -/
theorem genericFibreComparison (P : Prerequisites.{0})
    (dualityNaturality : DualAbelianBaseChangeNaturalityStatement.{0})
    (compatibility : RelativeFiniteWeilTransitionStatement.{0})
    {h : RationalProfiniteIntegerAdeleComparison}
    (hAway : PrimeToRationalProfiniteIntegerAdeleComparison h p)
    (Dat : HarrisKottwitzPrimeLocalDatum D C p)
    (Kp : PrimeLocalHyperspecialLevel D C p Dat) :
    GenericFibreComparisonStatement D C P dualityNaturality compatibility hAway Dat Kp := by
  refine ⟨NatIso.ofComponents
    (fun X => componentwiseLevelIso (P := P) Kp hAway compatibility dualityNaturality X.unop) ?_⟩
  intro X Y f
  ext U v
  funext c
  exact componentLevelIso_pullback (P := P) Kp hAway compatibility dualityNaturality f.unop c
    (componentMap f.unop.hom.left c) rfl U (v (componentMap f.unop.hom.left c))

end Langlands.Shimura.CentralSimpleUnitaryData.HarrisKottwitzPrimeLocalTuple
