import Langlands.Shimura.PEL.HarrisKottwitzIntegralProductFrame
import Langlands.Shimura.PEL.HarrisKottwitzProductOrbitLocalData
import Langlands.Shimura.PEL.HarrisKottwitzProjectedTateData
import Langlands.AbelianScheme.Tate.WeilAdelicLevelTransport

/-!
# The fixed product-level orbit of a generic integral tuple
-/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped NumberField TensorProduct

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
    {b : S ⟶ Spec (.of (PrimeLocalRingOfIntegers K p))}
    (Kp : PrimeLocalHyperspecialLevel D C p Dat) (s : S ⟶ Spec (.of K))
    (X : HarrisKottwitzPrimeLocalTuple Dat P b) (u : PolarizationNumerator X)
    {h : RationalProfiniteIntegerAdeleComparison}
    (hAway : PrimeToRationalProfiniteIntegerAdeleComparison h p)
    (compatibility : RelativeFiniteWeilTransitionStatement.{0})
    {U : TameLevel D p} (η : X.AwayLevel hAway compatibility U)

local notation "B" => X.abelian
local notation "W" => X.dualWitness
local notation "i" => X.rationalAction
local notation "ψ" => D.harrisHodgePELForm C
local notation "μ₀" => Langlands.Rationalization.ofHom u.numerator
local notation "hu" => cmBaseTorsionUnit s
local notation "Af" => FiniteAdeles ℚ
local notation "SourceGroup" => ScalarExtensionSimilitudePoints A A Af ψ
local notation "F[" a "]" => Tate.WeilAdelicFrame P.preservation P.composition P.unitCoherence
  P.associativity P.comparison P.symmetry P.stability (W).hasDual (W).geometry
  (W).inverseBundle (W).evaluation compatibility u.numerator h i A ψ (a).hom
local notation "localData[" a "]" => fullFrameLocalData D C p hAway P.preservation P.composition
  P.unitCoherence P.associativity P.comparison P.symmetry P.stability (W).hasDual (W).geometry
  (W).inverseBundle (W).evaluation compatibility (Over.mk (a).hom) μ₀ i Dat U
local notation "projected[" a "]" => projectedTateLocalData Dat U B (Over.mk (a).hom)
local notation "Λ[" a "]" => GroupScheme.Tate.PrimeAdic.integralImage (B).toGrp (Over.mk (a).hom) p
local notation "LevelSub" => ((hodgeLevelFunctor D C).obj (Kp.productLevelFunctor.obj U)).subgroup
local notation "rightAction[" a "]" => Tate.weilAdelicFrameRightAction P.preservation P.composition
  P.unitCoherence P.associativity P.comparison P.symmetry P.stability (W).hasDual (W).geometry
  (W).inverseBundle (W).evaluation compatibility u.numerator h i A ψ (a).hom

private def frameAt (a : HarrisGeometricPoint S) : F[a] :=
  integralProductFrame hAway compatibility Kp s X u a (η.represented a).choose

local notation "fAt[" a "]" => frameAt Kp s X u hAway compatibility η a

omit [IsCMField K] in
private theorem frameAt_data (a : HarrisGeometricPoint S) :
    localData[a] (fAt[a]) = ((Λ[a] : Set _), η.orbit a) := by
  exact (integralProductFrame_localData hAway compatibility Kp s X u a U (η.represented a).choose).trans
    (Prod.ext rfl (η.represented a).choose_spec.symm)

omit [IsCMField K] in
private theorem frameAt_path_data {a a' : HarrisGeometricPoint S}
    (e : fiberFunctor a.hom a.finiteFibers ≅ fiberFunctor a'.hom a'.finiteFibers)
    (g : F[a']) (hg : ∀ x : Af ⊗[ℚ] A, g.1 x =
      Tate.rationalFullTransport torsionFiniteEtale B hu e ((fAt[a]).1 x)) :
    localData[a'] g = localData[a'] (fAt[a']) := by
  have h₀ := fullFrameLocalData_eq_projectedTateLocalData Dat U B (Over.mk a.hom)
    P W compatibility hAway μ₀ i (fAt[a])
  have h₁ := fullFrameLocalData_eq_projectedTateLocalData Dat U B (Over.mk a'.hom)
    P W compatibility hAway μ₀ i g
  have he := projectedTateLocalData_path Dat U B torsionFiniteEtale hu e
    (fun x => (fAt[a]).1 x)
  have hdata := h₀.symm.trans (frameAt_data Kp s X u hAway compatibility η a)
  have hprim := primeTateImage_path (p := p) B torsionFiniteEtale hu e
  have haway := η.transport e
  let move (d : Set (Tate.PrimeAdic.Rational B (Over.mk a.hom) p) × TameOrbit U (X.AwayTate a)) :=
    ((Tate.PrimeAdic.rationalTransport torsionFiniteEtale B p (fun k =>
        hu (TateTwist.Divisibility.primePowerIndex (fun _ => True) p (fun _ => trivial) k)) e) '' d.1,
      TameOrbit.postcomp (X.awayPath e) d.2)
  exact h₁.trans ((congrArg (projected[a']) (funext hg)).trans
    (he.trans ((congrArg move hdata).trans ((Prod.ext hprim haway).trans
      (frameAt_data Kp s X u hAway compatibility η a').symm))))

variable [hμfin : ∀ k : Index (fun _ => True), IsFinite (GroupScheme.mu S k.val).X.hom]
    [hμet : ∀ k : Index (fun _ => True), Etale (GroupScheme.mu S k.val).X.hom]

local notation "leftAction[" a "]" => Tate.weilAdelicFrameMonodromyAction P.preservation
  P.composition P.unitCoherence P.associativity P.comparison P.symmetry P.stability compatibility
  rationalWeilGeometricTransport (W).hasDual (W).geometry (W).inverseBundle (W).evaluation
  u.numerator h i A ψ (a).hom (a).finiteFibers torsionFiniteEtale hu
local notation "commAction[" a "]" => Tate.weilAdelicFrameActionsComm P.preservation
  P.composition P.unitCoherence P.associativity P.comparison P.symmetry P.stability compatibility
  rationalWeilGeometricTransport (W).hasDual (W).geometry (W).inverseBundle (W).evaluation
  u.numerator h i A ψ (a).hom (a).finiteFibers torsionFiniteEtale hu
local notation "LevelAt[" a "]" => Tate.WeilAdelicLevel P.preservation P.composition P.unitCoherence
  P.associativity P.comparison P.symmetry P.stability compatibility rationalWeilGeometricTransport
  (W).hasDual (W).geometry (W).inverseBundle (W).evaluation u.numerator h i A ψ
  (a).hom (a).finiteFibers torsionFiniteEtale hu LevelSub

include η in
set_option maxHeartbeats 850000 in
/-- The prime lattice and the away-level orbit are fixed under geometric monodromy,
so the assembled frame gives an actual rational product-level structure. -/
def integralProductOrbit (a : HarrisGeometricPoint S) : LevelAt[a] := by
  letI : MulAction SourceGroupᵐᵒᵖ F[a] := rightAction[a]
  letI := leftAction[a]
  letI := commAction[a]
  refine ⟨RightOrbit.mk LevelSub (fAt[a]), ?_⟩
  intro γ
  let g : F[a] := γ • fAt[a]
  change RightOrbit.mk LevelSub g = RightOrbit.mk LevelSub (fAt[a])
  exact (productFrameOrbit_eq_iff_localData D C p Kp U hAway P W u.numerator
    compatibility i a.hom g (fAt[a])).mpr
      (frameAt_path_data Kp s X u hAway compatibility η (a := a) (a' := a) γ.asIso g (fun _ => rfl))

local notation "orbitAt[" a "]" => integralProductOrbit Kp s X u hAway compatibility η a

omit [IsCMField K] in
set_option maxHeartbeats 850000 in
/-- The local data of the fixed product-level orbit are those of the given integral object. -/
theorem integralProductOrbit_localData (a : HarrisGeometricPoint S) :
    productOrbitLocalData D C p Kp U hAway P W u.numerator compatibility i a.hom (orbitAt[a]).1 =
      ((Λ[a] : Set _), η.orbit a) :=
  frameAt_data Kp s X u hAway compatibility η a

local notation "moveOrbit" => Tate.weilAdelicLevelTransport P.preservation P.composition
  P.unitCoherence P.associativity P.comparison P.symmetry P.stability compatibility
  rationalWeilGeometricTransport (W).hasDual (W).geometry (W).inverseBundle (W).evaluation
  u.numerator h i A ψ torsionFiniteEtale hu
local notation "moveFrame" => Tate.weilAdelicFrameTransport P.preservation P.composition
  P.unitCoherence P.associativity P.comparison P.symmetry P.stability compatibility
  rationalWeilGeometricTransport (W).hasDual (W).geometry (W).inverseBundle (W).evaluation
  u.numerator h i A ψ torsionFiniteEtale hu

omit [IsCMField K] in
set_option maxHeartbeats 850000 in
/-- The fixed product-level orbits over the different geometric points give
one compatible system under actual path transport. -/
theorem integralProductOrbit_path {a a' : HarrisGeometricPoint S}
    (e : fiberFunctor a.hom a.finiteFibers ≅ fiberFunctor a'.hom a'.finiteFibers) :
    moveOrbit LevelSub e (orbitAt[a]) = orbitAt[a'] := by
  let : MulAction SourceGroupᵐᵒᵖ F[a'] := rightAction[a']
  apply Subtype.ext
  let g : F[a'] := moveFrame e (fAt[a])
  change RightOrbit.mk LevelSub g = RightOrbit.mk LevelSub (fAt[a'])
  exact (productFrameOrbit_eq_iff_localData D C p Kp U hAway P W u.numerator
    compatibility i a'.hom g (fAt[a'])).mpr
      (frameAt_path_data Kp s X u hAway compatibility η e g (fun _ => rfl))

end Langlands.Shimura.CentralSimpleUnitaryData.HarrisKottwitzPrimeLocalTuple
