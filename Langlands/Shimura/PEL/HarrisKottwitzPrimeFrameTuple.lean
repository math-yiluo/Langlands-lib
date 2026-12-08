import Langlands.Shimura.PEL.HarrisKottwitzGenericDeterminant
import Langlands.Shimura.PEL.HarrisKottwitzOrderReflection
import Langlands.Shimura.PEL.HarrisKottwitzPrimeFramePolarization
import Langlands.Shimura.PEL.HarrisKottwitzPrimeLocalBaseChange
import Langlands.Shimura.PEL.HarrisTaylorCMBaseAdmissibility

/-! # A Harris integral tuple from a prime frame on the generic base -/

open CategoryTheory AlgebraicGeometry

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option quotPrecheck false

namespace Langlands.Shimura.CentralSimpleUnitaryData.HarrisKottwitzPrimeLocalTuple

open NumberField Langlands.AbelianScheme Langlands.AbelianScheme.PolarizedFiniteLevel
open Langlands.AlgebraicGeometry.FiniteEtale Langlands.AlgebraicGeometry.Picard
open Langlands.Shimura.PEL HarrisPolarizedWeilLevel HarrisTaylorCMWeilLevel

variable {E K A : Type}
    [Field E] [NumberField E] [IsTotallyReal E]
    [Field K] [NumberField K] [IsTotallyComplex K] [IsCMField K]
    [Algebra E K] [Algebra.IsQuadraticExtension E K]
    [Ring A] [Algebra E A] [Algebra K A] [IsScalarTower E K A]
    [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ K A]
    {n : ℕ} (D : CentralSimpleUnitaryData E K A n)
    {L : Type} [Field L] [NumberField L] [IsCMField L] [Algebra.IsQuadraticExtension ℚ L]
    [Algebra L K] {τ₀ : L →+* ℂ}
    (C : HarrisSignatureCharts D.toSecondKindInvolution n
      (harrisCMSection E (algebraMap L K) τ₀))
    (p : ℕ) [Fact p.Prime] (Dat : HarrisKottwitzPrimeLocalDatum D C p)

variable (P : Prerequisites.{0}) {S : Scheme.{0}} [QuasiSeparatedSpace S] [IsLocallyNoetherian S]
    [ConnectedSpace S] (s : S ⟶ Spec (.of K)) {X : AbelianScheme S}
    (W : DualWitness X) (mu : X ⟶ W.dual P) (compatibility : RelativeFiniteWeilTransitionStatement.{0})
    (htor : TorsionFiniteEtaleStatement.{0}) (ρ : A →ₐ[ℚ] End0 X)
    {Ω : Type} [Field Ω] [IsAlgClosed Ω] [CharZero Ω] (t : Spec (.of Ω) ⟶ S)

local notation "T" => Over.mk t
local notation "DX" => W.dual P
local notation "hu" => cmBaseTorsionUnit s
variable (f : PrimeWeilHom0Frame p P.preservation P.composition P.unitCoherence
      P.associativity P.comparison P.symmetry P.stability W.hasDual W.geometry W.inverseBundle
      W.evaluation compatibility (Over.mk t) (homToHom0 mu) A ρ A (D.harrisHodgePELForm C))
    (himage : primeFrameLattice D C p Dat X (Over.mk t) ρ f.1 =
      GroupScheme.Tate.PrimeAdic.integralImage X.toGrp (Over.mk t) p)

private def frameOrderAction : Dat.order →ₐ[PrimeLocalIntegers p] EndP p X :=
  orderActionOfPrimeImage D C p Dat X htor hu t ρ fun b y hy => by
    rw [← himage] at hy ⊢
    exact primeFrameLattice_order_stable D C p Dat X T ρ f.1 b.property hy

local notation "j" => frameOrderAction D C p Dat P s W mu compatibility htor ρ t f himage
local notation "q" => primeFramePolarizationScale D C p P W (homToHom0 mu) compatibility ρ t f

omit [IsCMField K] [CharZero Ω] in
private theorem frameOrderAction_rational (b : Dat.order) :
    endPToEnd0 p X (j b) = ρ b :=
  endPToEnd0_orderActionOfPrimeImage D C p Dat X htor hu t ρ _ b

variable (hmu : W.IsPolarization P mu)
    (hstar : letI : StarRing A := auxiliaryStarRing D C
      IsInvolutionCompatible P.preservation P.composition P.unitCoherence P.associativity
        P.comparison P.symmetry P.stability W.hasDual (W.additivity P W)
        W.inverseBundle W.evaluation W.geometry ρ.toRingHom (homToHom0 mu))
    (hdim : HarrisTaylor.PrescribedRelativeDimension E X n)
    (hdet : D.HarrisRationalLieDeterminantCondition C
      (isCMSection_harrisCMSection E (algebraMap L K) τ₀)
      (D.harrisTaylorReflexStructure C (s ≫ cmConjugationBaseMap E K)) X ρ)

/-- Assemble the integral Harris tuple from an actual polarized action and
a prime frame carrying the reference lattice onto the integral Tate image. -/
def primeFrameTuple : HarrisKottwitzPrimeLocalTuple Dat P (s ≫ primeLocalGenericMap K p) := by
  letI : StarRing A := auxiliaryStarRing D C
  let pol := primeFramePrimeToPPolarization D C p Dat P W mu compatibility htor hu ρ t hmu f himage
  have hr := frameOrderAction_rational D C p Dat P s W mu compatibility htor ρ t f himage
  refine ⟨X, W.isLocallyHProjective P mu hmu, hdim, W, pol.1, pol.2.1, j, ?_, ?_⟩
  · intro b
    change compP p X X DX (j (Dat.orderInvolution b)).asHom pol.1 =
      compP p X DX DX pol.1 (W.dualP P p W (j b).asHom)
    apply homPToHom0_injective p hu X DX
    have hEnd (a : Dat.order) :
        homPToHom0 p X X (j a).asHom = (ρ a).asHom :=
      congrArg CategoryTheory.End.asHom (hr a)
    rw [homPToHom0_compP, homPToHom0_compP, DualWitness.homPToHom0_dualP P p W W,
      show homPToHom0 p X DX pol.1 = q • homToHom0 mu from pol.2.2,
      hEnd (Dat.orderInvolution b), hEnd b]
    have hs := IsInvolutionCompatible.smul P.preservation P.composition P.unitCoherence
      P.associativity P.comparison P.symmetry P.stability W.hasDual (W.additivity P W)
      W.inverseBundle W.evaluation W.geometry hstar q (Dat.orderInvolution b : A)
    have hinv : star (Dat.orderInvolution b : A) = b :=
      (D.harrisHodgePELAlgebra C).involution.involutive (b : A)
    rw [hinv] at hs
    exact hs
  · exact (genericDeterminantCondition_iff Dat s X j ρ (fun b => (hr b).symm)).mpr hdet

local notation "tuple" =>
  primeFrameTuple D C p Dat P s W mu compatibility htor ρ t f himage hmu hstar hdim hdet

/-- Rationalizing the tuple action recovers the action used in the frame. -/
theorem primeFrameTuple_rationalAction : (tuple).rationalAction = ρ := by
  apply AlgHom.toLinearMap_injective
  apply Module.Basis.ext Dat.ratBasis
  intro k
  rw [Dat.ratBasis_apply]
  change (tuple).rationalAction (Dat.basis k : A) = ρ (Dat.basis k : A)
  rw [(tuple).rationalAction_order]
  exact frameOrderAction_rational D C p Dat P s W mu compatibility htor ρ t f himage _

/-- The tuple polarization rationalizes to the positive scaling of the
polarization used in the frame. -/
theorem primeFrameTuple_rationalPolarization :
    homPToHom0 p X DX (tuple).polarization = q • homToHom0 mu :=
  (primeFramePrimeToPPolarization D C p Dat P W mu compatibility htor hu ρ t hmu f himage).2.2

end Langlands.Shimura.CentralSimpleUnitaryData.HarrisKottwitzPrimeLocalTuple
