import Langlands.Shimura.PEL.HarrisCMOrdinaryMarkedAction
import Langlands.Shimura.PEL.HarrisTaylorCMPrincipalFiniteDatum

/-! # The principal normalized representative of a compatible marked action -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj TensorProduct

set_option autoImplicit false
set_option maxHeartbeats 2500000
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
    (s : HarrisGeometricPoint Z.obj.left)

local notation "T" => Over.mk u
local notation "b" => a.pullback u
local notation "O" => D.harrisHodgePELIntegralOrder C

private local instance mkQuasiSeparated {V W : Scheme.{0}}
    [QuasiSeparatedSpace V] (q : V ⟶ W) : QuasiSeparatedSpace (Over.mk q).left :=
  inferInstanceAs (QuasiSeparatedSpace V)

variable
    (action : D.harrisHodgePELIntegralOrder C →+*
      CategoryTheory.End ((AbelianScheme.baseChange u).obj a.abelian))
    (valid : harrisIntegralCMFullActionCondition D C P p a.abelian
      a.dualWitness a.polarization (Over.mk u) action)
    (marked : harrisOrdinaryPointwiseMarking D C P p m a compatibility h
      (Over.mk u) action valid)
    {U : HarrisLevel D}
    (hU : ((hodgeLevelFunctor D C).obj U).toSubgroup = harrisIntegralAdeleCongruence D C m.val)

local notation "ne" => (Nonempty.intro (s.hom (IsLocalRing.closedPoint s.Ω)))
local notation "X" => harrisOrdinaryJointAction D C P p m a T ne action valid
local notation "actX" => harrisOrdinaryJointActionRestriction D C P p m a T ne action valid

set_option maxRecDepth 4096 in
/-- The actual compatible marked action gives a normalized Harris
representative at the original principal level. -/
def principalRepresentativeOfOrdinaryAction :
    TateNormalizedCMRepresentative D C P Z compatibility h s.hom s.finiteFibers htor U := by
  let := auxiliaryStarRing D C
  have hdet := harrisIntegralCMFullActionPolarizedActionOfDimension_condition
    D C P p a.abelian a.dualWitness a.polarization a.polarized T ne a.dimension action valid
  have hx : D.HarrisTaylorCMDeterminantDimensionCondition C Z.obj.hom
      (X).actionObj.abelianScheme (X).actionObj.action := by
    change D.HarrisTaylorCMDeterminantDimensionCondition C (u ≫ p)
      (X).actionObj.abelianScheme (X).actionObj.action at hdet
    rw [overField] at hdet
    exact hdet
  exact tateNormalizedCMPrincipalRepresentativeOfMarking D C P Z compatibility h htor s m hU
    X hx actX ⟨(b).level, marked s⟩

variable (hd : HarrisPrimitiveOrdinaryDegreeUniform D C P compatibility h d) (hdpos : 0 < d)

local notation "rep" => principalRepresentativeOfOrdinaryAction D C P compatibility h htor
  p m a Z u overField s action valid marked hU
local notation "datum" => tateNormalizedCMPrincipalFiniteDatum D C P Z compatibility h htor
  s m hU hd rep

include hdpos in
/-- The ordinary datum of the reconstructed representative is canonically
polarized-isomorphic to the actual pulled-back ordinary datum. -/
def principalRepresentativeOfOrdinaryAction_datumIso : PolarizedIso datum b := by
  let := auxiliaryStarRing D C
  have hdeg : HasDegreeSquare (rep).data.1.polarization d := (b).degree
  have hpol : (datum).polarization = (b).polarization :=
    tateNormalizedCMPrincipalFiniteDatum_polarization_eq D C P Z compatibility h htor
      s m hU hd rep hdpos hdeg
  have hlev : (datum).level = (b).level := by
    unfold principalRepresentativeOfOrdinaryAction
    apply tateNormalizedCMPrincipalFiniteDatum_ofMarking_level
  refine
    { abelianIso := Iso.refl _
      polarization_eq := hpol.trans (PolarizedIso.refl b).polarization_eq
      level_eq := ?_ }
  intro j
  change levelIsoLinear (Iso.refl (b).abelian) (Over.mk (𝟙 Z.obj.left)) m.val
    ((datum).level.sections j) = (b).level.sections j
  rw [hlev]
  exact (PolarizedIso.refl b).level_eq j

omit [IsCMField F] in
include hdpos in
/-- The canonical comparison identifies the integral order action literally. -/
theorem principalRepresentativeOfOrdinaryAction_datumIso_intertwines (z : O) :
    letI := auxiliaryStarRing D C
    let e := principalRepresentativeOfOrdinaryAction_datumIso D C P compatibility h htor
      p m a Z u overField s action valid marked hU hd hdpos
    ((rep).restriction.action z).asHom ≫ e.abelianIso.hom =
      e.abelianIso.hom ≫ (action z).asHom := by
  let := auxiliaryStarRing D C
  change (action z).asHom ≫ 𝟙 _ = 𝟙 _ ≫ (action z).asHom
  simp only [Category.comp_id, Category.id_comp]

end Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel
