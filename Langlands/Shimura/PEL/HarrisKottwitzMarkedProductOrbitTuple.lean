import Langlands.Shimura.PEL.HarrisKottwitzAwayLevelFromProductOrbit
import Langlands.Shimura.PEL.HarrisKottwitzPrimeFrameTuple

/-! # An integral Harris tuple with the tame level of a marked product orbit -/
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
    (Kp : PrimeLocalHyperspecialLevel D C p Dat) (s : S ⟶ Spec (.of K))
    {B : AbelianScheme S} (W : DualWitness B) (μ : B ⟶ W.dual P)
    {h : RationalProfiniteIntegerAdeleComparison}
    (hAway : PrimeToRationalProfiniteIntegerAdeleComparison h p)
    (compatibility : RelativeFiniteWeilTransitionStatement.{0}) (U : TameLevel D p)
    (a : HarrisGeometricPoint S)

local notation "ψ" => D.harrisHodgePELForm C
local notation "hu" => cmBaseTorsionUnit s
local notation "T" => Over.mk a.hom
local notation "G" => ScalarExtensionSimilitudePoints A A (FiniteAdeles ℚ) ψ
local notation "LevelSub" => ((hodgeLevelFunctor D C).obj (Kp.productLevelFunctor.obj U)).subgroup
local notation "F[" ρ "]" => Tate.WeilAdelicFrame P.preservation P.composition P.unitCoherence
  P.associativity P.comparison P.symmetry P.stability W.hasDual W.geometry
  W.inverseBundle W.evaluation compatibility μ h ρ A ψ a.hom
local notation "Level[" ρ "]" => Tate.WeilAdelicLevel P.preservation P.composition P.unitCoherence
  P.associativity P.comparison P.symmetry P.stability compatibility rationalWeilGeometricTransport
  W.hasDual W.geometry W.inverseBundle W.evaluation μ h ρ A ψ
  a.hom a.finiteFibers torsionFiniteEtale hu LevelSub
local notation "data[" ρ "]" => productOrbitLocalData D C p Kp U hAway P W μ compatibility ρ a.hom

private def actionLevelCast {ρ ρ' : A →ₐ[ℚ] End0 B} (hρ : ρ = ρ') (l : Level[ρ]) : Level[ρ'] :=
  hρ ▸ l

omit [IsCMField K] [IsLocallyNoetherian S] [ConnectedSpace S] in
private theorem actionLevelCast_data {ρ ρ' : A →ₐ[ℚ] End0 B} (hρ : ρ = ρ') (l : Level[ρ]) :
    data[ρ'] (actionLevelCast Kp s W μ compatibility U a hρ l).1 = data[ρ] l.1 := by
  subst ρ'
  rfl

variable (ρ : A →ₐ[ℚ] End0 B) [CharZero a.Ω]
local notation "primePart[" f "]" => (splitWeilHom0Frame p hAway P.preservation P.composition
  P.unitCoherence P.associativity P.comparison P.symmetry P.stability W.hasDual W.geometry
  W.inverseBundle W.evaluation compatibility T (homToHom0 μ) A ρ A ψ f).1.1
local notation "image" => GroupScheme.Tate.PrimeAdic.integralImage B.toGrp T p

variable (hμ : W.IsPolarization P μ)
    (hstar : letI : StarRing A := auxiliaryStarRing D C
      IsInvolutionCompatible P.preservation P.composition P.unitCoherence
        P.associativity P.comparison P.symmetry P.stability W.hasDual (W.additivity P W)
        W.inverseBundle W.evaluation W.geometry ρ.toRingHom (homToHom0 μ))
    (hdim : HarrisTaylor.PrescribedRelativeDimension E B n)
    (hdet : D.HarrisRationalLieDeterminantCondition C
      (isCMSection_harrisCMSection E (algebraMap L K) τ₀)
      (D.harrisTaylorReflexStructure C (s ≫ cmConjugationBaseMap E K)) B ρ)

local notation "tuple[" f "," hf "]" => primeFrameTuple D C p Dat P s W μ compatibility
  torsionFiniteEtale ρ a.hom (primePart[f]) hf hμ hstar hdim hdet
local notation "scale[" f "]" => primeFramePolarizationScale D C p P W (homToHom0 μ)
  compatibility ρ a.hom (primePart[f])

set_option maxHeartbeats 1300000 in
/-- The integral tuple constructed from a marked prime frame has the tame
level of the given product orbit for the same polarized model. -/
def primeFrameTupleAwayLevel (f : F[ρ])
    (hf : primeFrameLattice D C p Dat B T ρ (primePart[f]).1 = image) (l : Level[ρ]) :
    {η : (tuple[f,hf]).AwayLevel hAway compatibility U // η.orbit a = (data[ρ] l.1).2} := by
  let X := tuple[f,hf]
  have hρ : ρ = X.rationalAction :=
    (primeFrameTuple_rationalAction D C p Dat P s W μ compatibility torsionFiniteEtale
      ρ a.hom (primePart[f]) hf hμ hstar hdim hdet).symm
  let l' : Level[X.rationalAction] := actionLevelCast Kp s W μ compatibility U a hρ l
  let q := Units.mk0 (scale[f])
    (primeFramePolarizationScale_pos D C p P W (homToHom0 μ) compatibility ρ a.hom
      (primePart[f])).ne'
  have hq : homPToHom0 p B (W.dual P) X.polarization = (q : ℚ) • homToHom0 μ :=
    primeFrameTuple_rationalPolarization D C p Dat P s W μ compatibility torsionFiniteEtale
      ρ a.hom (primePart[f]) hf hμ hstar hdim hdet
  let level := awayLevelOfProductOrbit Kp s X μ hAway compatibility U a l' q hq
  refine ⟨level, ?_⟩
  exact (awayLevelOfProductOrbit_origin Kp s X μ hAway compatibility U a l' q hq).trans
    (congrArg Prod.snd (actionLevelCast_data Kp s W μ hAway compatibility U a hρ l))

end Langlands.Shimura.CentralSimpleUnitaryData.HarrisKottwitzPrimeLocalTuple
