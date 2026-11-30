import Langlands.CategoryTheory.Renard.ProgeneratorChange
import Langlands.Shimura.PEL.HarrisCMPrincipalActionRepresentative
import Langlands.Shimura.PEL.HarrisIntegralRosatiComparison
import Langlands.Shimura.PEL.HarrisTaylorCMOriginalActionLift

/-! # Transport of a principal Harris representative to an ordinary datum -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj TensorProduct

set_option autoImplicit false
set_option maxHeartbeats 2900000
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option quotPrecheck false

namespace Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel

open NumberField _root_.Algebra Langlands.AbelianScheme
open Langlands.AbelianScheme.PolarizedFiniteLevel
open Langlands.AlgebraicGeometry.Picard HarrisPolarizedWeilLevel
open Langlands.GroupScheme.Tate (Index)

variable {E F A : Type}
    [Field E] [NumberField E] [IsTotallyReal E]
    [Field F] [NumberField F] [IsTotallyComplex F] [IsCMField F]
    [Algebra E F] [IsQuadraticExtension E F]
    [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
    [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ F A] [IsScalarTower ℚ E F]
    {n : ℕ} (D : CentralSimpleUnitaryData E F A n)
    {L : Type} [Field L] [NumberField L] [IsCMField L]
    [IsQuadraticExtension ℚ L] [Algebra L F]
    {τ₀ : L →+* ℂ}
    (C : HarrisSignatureCharts D.toSecondKindInvolution n
      (harrisCMSection E (algebraMap L F) τ₀))
    (P : Prerequisites.{0}) (compatibility : RelativeFiniteWeilTransitionStatement.{0})
    (h : Global.RationalProfiniteIntegerAdeleComparison) (htor : TorsionFiniteEtaleStatement.{0})
    {S : Scheme.{0}} (p : S ⟶ Spec (.of F))
    {d : ℕ} (m : Index (fun _ => True))
    (a : Datum P S (Module.finrank ℚ E * n ^ 2) d m.val)
    (Z : AdmissibleCMBaseCategory D C P.preservation P.composition P.unitCoherence
      P.associativity P.comparison P.symmetry P.stability P.square P.universality)
    (u : Z.obj.left ⟶ S) (overField : u ≫ p = Z.obj.hom)
    (s : HarrisGeometricPoint Z.obj.left) {U : HarrisLevel D}
    (hU : ((hodgeLevelFunctor D C).obj U).toSubgroup = harrisIntegralAdeleCongruence D C m.val)
    (hd : HarrisPrimitiveOrdinaryDegreeUniform D C P compatibility h d) (hdpos : 0 < d)
    (x : TateNormalizedCMRepresentative D C P Z compatibility h s.hom s.finiteFibers htor U)

local notation "T" => Over.mk u
local notation "givenDatum" => tateNormalizedCMPrincipalFiniteDatum D C P Z compatibility h htor
  s m hU hd x
local notation "b" => a.pullback u
local notation "O" => D.harrisHodgePELIntegralOrder C
local notation "X" => x.data.1
local notation "actX" => x.restriction.action
local notation "W" => (givenDatum).dualWitness
local notation "W'" => (b).dualWitness

private local instance mkQuasiSeparated {V V' : Scheme.{0}}
    [QuasiSeparatedSpace V] (q : V ⟶ V') : QuasiSeparatedSpace (Over.mk q).left :=
  inferInstanceAs (QuasiSeparatedSpace V)

private local instance mkConnected {V V' : Scheme.{0}}
    [ConnectedSpace V] (q : V ⟶ V') : ConnectedSpace (Over.mk q).left :=
  inferInstanceAs (ConnectedSpace V)

private local instance mkLocallyNoetherian {V V' : Scheme.{0}}
    [IsLocallyNoetherian V] (q : V ⟶ V') : IsLocallyNoetherian (Over.mk q).left :=
  inferInstanceAs (IsLocallyNoetherian V)

variable (iso : PolarizedIso
    (tateNormalizedCMPrincipalFiniteDatum D C P Z compatibility h htor s m hU hd x)
    (a.pullback u))

local notation "e" => (iso).abelianIso

/-- The marked isomorphism transports the given literal integral order action
by the published conjugation ring equivalence of endomorphism rings. -/
def principalTransportedOrderAction :
    O →+* CategoryTheory.End ((AbelianScheme.baseChange u).obj a.abelian) := by
  let := auxiliaryStarRing D C
  exact (Langlands.Renard.ProgeneratorTransport.endRingEquivOfIso e).toRingHom.comp actX

local notation "actY" => principalTransportedOrderAction D C P compatibility h htor
  m a Z u s hU hd x iso

omit [IsCMField F] in
/-- Conjugation intertwines the original and transported order endomorphisms. -/
theorem principalTransportedOrderAction_intertwines (z : O) :
    letI := auxiliaryStarRing D C
    (actX z).asHom ≫ (e).hom = (e).hom ≫ (actY z).asHom := by
  let := auxiliaryStarRing D C
  change (actX z).asHom ≫ (e).hom = (e).hom ≫ ((e).conj (actX z)).asHom
  rw [Iso.conj_apply_asHom, Iso.hom_inv_id_assoc]

variable (hDegree : letI := auxiliaryStarRing D C
  HasDegreeSquare x.data.1.polarization d)

set_option maxHeartbeats 4400000 in
omit [IsCMField F] in
include overField hdpos hDegree in
/-- The transported action satisfies the exact integral equations on the
actual pullback of the ordinary datum. -/
theorem principalTransportedOrderAction_condition :
    harrisIntegralCMFullActionCondition D C P p a.abelian
      a.dualWitness a.polarization T actY := by
  let := auxiliaryStarRing D C
  have he := principalTransportedOrderAction_intertwines D C P compatibility h htor
    m a Z u s hU hd x iso
  have hp := tateNormalizedCMPrincipalFiniteDatum_polarization_eq D C P Z compatibility h htor
    s m hU hd x hdpos hDegree
  constructor
  · have hh := integralRosatiEquations_comparison_iff D C P.preservation P.composition
      P.unitCoherence P.associativity P.comparison P.symmetry P.stability
      (W').hasDual (W').inverseBundle (W').evaluation (W').geometry
      (W).hasDual (W).inverseBundle (W).evaluation (W).geometry e actY actX he (b).polarization
    have hpol : (X).polarization = integralRosatiComparisonMap P.preservation P.composition
        P.unitCoherence P.associativity P.comparison P.symmetry P.stability
        (W').hasDual (W').inverseBundle (W').evaluation (W').geometry
        (W).hasDual (W).inverseBundle (W).evaluation (W).geometry e (b).polarization :=
      hp.symm.trans iso.polarization_eq
    rw [← hpol] at hh
    exact hh.mp (integralCMRepresentative_integralRosati D C P Z compatibility h s.hom
      s.finiteFibers htor x.toIntegralCMRepresentative)
  · let i := D.harrisHodgePELRationalAction C (givenDatum).abelian actX
    let i' := D.harrisHodgePELRationalAction C (b).abelian actY
    have hi : i = (X).actionObj.action :=
      integralCMRepresentative_rationalAction D C P Z compatibility h s.hom
        s.finiteFibers htor x.toIntegralCMRepresentative
    have hlinear (z : A) :
        comp0 (givenDatum).abelian (givenDatum).abelian (b).abelian (i z).asHom
            (homToHom0 (e).hom) =
          comp0 (givenDatum).abelian (b).abelian (b).abelian (homToHom0 (e).hom)
            (i' z).asHom :=
      integralActionRationalExtension_intertwines (B := (givenDatum).abelian) (C := (b).abelian)
        (D.harrisHodgePELIntegralBasis C) actX actY (e).hom he z
    change D.HarrisTaylorCMRationalLieDeterminantCondition C (u ≫ p) (b).abelian i'
    rw [overField]
    apply (D.harrisTaylorCMRationalLieDeterminantCondition_iso C Z.obj.hom i i'
      (Rationalization.inclusion.mapIso e) hlinear).mp
    rw [hi]
    exact x.condition.1

local notation "valid" => principalTransportedOrderAction_condition D C P compatibility h htor
  p m a Z u overField s hU hd hdpos x iso hDegree

omit [IsCMField F] in
include overField hdpos hDegree in
/-- The transported ordered marking is compatible at every geometric point
of the connected admissible test. -/
theorem principalTransportedOrderAction_marked :
    harrisOrdinaryPointwiseMarking D C P p m a compatibility h T actY valid := by
  let := auxiliaryStarRing D C
  let Y := harrisOrdinaryJointAction D C P p m a T
    ⟨s.hom (IsLocalRing.closedPoint s.Ω)⟩ actY valid
  let restrictionY := harrisOrdinaryJointActionRestriction D C P p m a T
    ⟨s.hom (IsLocalRing.closedPoint s.Ω)⟩ actY valid
  have hpol : (X).polarization = DualWitness.transportMap P e
      (PolarizedWeilLevel.PolarizedAction.dualWitness P X)
      (PolarizedWeilLevel.PolarizedAction.dualWitness P Y) Y.polarization :=
    (tateNormalizedCMPrincipalFiniteDatum_polarization_eq D C P Z compatibility h htor
      s m hU hd x hdpos hDegree).symm.trans iso.polarization_eq
  have he := principalTransportedOrderAction_intertwines D C P compatibility h htor
    m a Z u s hU hd x iso
  have hmark := (harrisPrincipalFullLevelCondition_iff_actionIso D C P X Y e x.restriction
    restrictionY he compatibility h s.hom Z.property.pairAdditivity hpol m
    (givenDatum).level (b).level iso.level_eq).mp
      (tateNormalizedCMPrincipalFiniteDatum_marking D C P Z compatibility h htor s m hU hd x)
  intro t
  exact (harrisOrdinaryJointMarkingCompatible_iff_point D C P p m a T compatibility h htor
    actY valid ((hodgeLevelFunctor D C).obj U) hU s t).mp hmark

end Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel
