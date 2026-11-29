import Langlands.Shimura.PEL.HarrisTaylorCMCompactChartComparison
import Langlands.AbelianScheme.RationalAlgebraActionEtaleDescent

/-! # The original rational algebra actions on the descended Harris CM charts -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped CategoryTheory.MonObj TensorProduct

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option quotPrecheck false

namespace Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel

open NumberField _root_.Algebra Langlands.AbelianScheme HarrisPolarizedWeilLevel
open Langlands.AbelianScheme.PolarizedFiniteLevel
open Langlands.AlgebraicGeometry.Picard Langlands.Scheme.Modules Langlands.SchemeModule
open Langlands.AlgebraicGeometry.FiniteEtale Langlands.GroupScheme
open GroupScheme.Tate (Index)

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
  (P : Prerequisites.{0})
  (compatibility : RelativeFiniteWeilTransitionStatement.{0})
  (h : Global.RationalProfiniteIntegerAdeleComparison)
  (htor : TorsionFiniteEtaleStatement.{0})

local notation "Bases" => AdmissibleCMBaseCategory D C P.preservation P.composition
  P.unitCoherence P.associativity P.comparison P.symmetry P.stability P.square P.universality
local notation "tower" => unpointedClassTower D C P.preservation P.composition P.unitCoherence
  P.associativity P.comparison P.symmetry P.stability P.square P.universality compatibility h htor
local notation "DescentFamily" => CompactTateCMDescentFamily D C P compatibility h htor
local notation "ab" x:max => letI := auxiliaryStarRing D C; (x).data.1.actionObj.abelianScheme

variable (dualityNaturality : DualAbelianBaseChangeNaturalityStatement.{0})
  (polarizationStability : PolarizationBaseChangeStatement.{0})

local notation "connectedClasses" => unpointedClassTowerPresheaf D C P.preservation P.composition
  P.unitCoherence P.associativity P.comparison P.symmetry P.stability P.square P.universality
  dualityNaturality polarizationStability compatibility h htor
local notation "rigidity" U:max => CMGeometricCoarseRigidity D C P.preservation P.composition
  P.unitCoherence P.associativity P.comparison P.symmetry P.stability P.square P.universality
  compatibility h htor U

namespace CompactTateCMDescentFamily

open GroupScheme.Descent

local notation "pullAt" => CompactTateCMRepresentative.pullbackAt D C P compatibility h htor
  dualityNaturality polarizationStability
local notation "datum" => coverDatum D C P compatibility h htor dualityNaturality polarizationStability

local notation "PolarizedDescent" => PolarizedCoverDescent D C P compatibility h htor
local notation "atChart" => PolarizedCoverDescent.comparisonAtChart D C P compatibility h htor

local notation "act" x:max => letI := auxiliaryStarRing D C; (x).data.1.actionObj
local notation "transWitness" => transitionWitness D C P compatibility h htor
  dualityNaturality polarizationStability

/-- Carry the original rational action to the restriction of the global abelian scheme. -/
def PolarizedCoverDescent.actionAtChart {S : Bases} {K : Type} {W : K → Bases} {U : HarrisLevel D}
    {v : ∀ i, (tower (W i)).obj U} {M : DescentFamily W U v} {g : ∀ i, W i ⟶ S}
    {d : GroupScheme.Descent.Datum (coverMap D C P g) (coverAbelian D C P compatibility h htor M).toGrp}
    (R : PolarizedDescent M g d) (i : K) : A →ₐ[ℚ] End0 ((AbelianScheme.baseChange (g i).hom.left).obj R.abelian) :=
  (end0Conj (atChart R i)).toAlgHom.comp (act (M.representative i)).action

local notation "actionAt" => PolarizedCoverDescent.actionAtChart D C P compatibility h htor

set_option maxHeartbeats 9600000 in
/-- The transported chart actions match under the canonical rational Hom comparisons. -/
theorem PolarizedCoverDescent.actionAtChart_compatible
    {S : Bases} {K : Type} {W : K → Bases} {U : HarrisLevel D}
    {v : ∀ i, (tower (W i)).obj U} {M : DescentFamily W U v} (g : ∀ i, W i ⟶ S)
    (hv : Presieve.Arrows.Compatible ((connectedClasses).flip.obj U) g v)
    (G0 : ConnectedGeometricPointHomFaithfulnessStatement.{0}) (hRigid : rigidity U)
    (het : ∀ i, Etale (g i).hom.left)
    (R : PolarizedDescent M g (datum M g hv G0 hRigid het))
    {T : Scheme.{0}} [IsLocallyNoetherian T] [ConnectedSpace T] {i j : K}
    (a : T ⟶ (W i).obj.left) (b : T ⟶ (W j).obj.left)
    (hab : a ≫ (g i).hom.left = b ≫ (g j).hom.left) (x : A) :
    let c := AbelianScheme.baseChangeSquareIso (g i).hom.left (g j).hom.left a b hab R.abelian
    comp0 _ _ _ (rationalBaseChangeHom a (actionAt R i x).asHom) (homToHom0 c.hom) =
      comp0 _ _ _ (homToHom0 c.hom) (rationalBaseChangeHom b (actionAt R j x).asHom) := by
  let s := a ≫ (W i).obj.hom
  have hb : b ≫ (W j).obj.hom = s := by
    dsimp only [s]
    rw [← Over.w (g i).hom, ← Over.w (g j).hom, ← Category.assoc, ← Category.assoc, hab]
  let z := Classical.arbitrary (HarrisGeometricPoint T)
  let e := transWitness M g hv s a b rfl hb hab z
  let I := atChart R i
  let J := atChart R j
  let I' := (AbelianScheme.baseChange a).mapIso I
  let J' := (AbelianScheme.baseChange b).mapIso J
  let c := AbelianScheme.baseChangeSquareIso (g i).hom.left (g j).hom.left a b hab R.abelian
  let X := ab (M.representative i)
  let Y := ab (M.representative j)
  let X' := (AbelianScheme.baseChange a).obj X
  let Y' := (AbelianScheme.baseChange b).obj Y
  let A' := (AbelianScheme.baseChange a).obj ((AbelianScheme.baseChange (g i).hom.left).obj R.abelian)
  let B' := (AbelianScheme.baseChange b).obj ((AbelianScheme.baseChange (g j).hom.left).obj R.abelian)
  let L := (act (M.representative i)).action x
  let N := (act (M.representative j)).action x
  let L' := rationalBaseChangeEnd a X L
  let N' := rationalBaseChangeEnd b Y N
  let t : X' ≅ Y' := e.integralIso
  have heq : I' ≪≫ t = c ≪≫ J' :=
    PolarizedCoverDescent.comparisonAtChart_square D C P compatibility h htor
      dualityNaturality polarizationStability g hv G0 hRigid het R s a b rfl hb hab z
  have hm : homToHom0 t.hom = RationalAlgebraAction.hom0 e.rationalIso.hom := e.hom_eq
  have hf : comp0 X' X' Y' L'.asHom (homToHom0 t.hom) =
      comp0 X' Y' Y' (homToHom0 t.hom) N'.asHom := by
    have h0 : comp0 X' X' Y' L'.asHom (RationalAlgebraAction.hom0 e.rationalIso.hom) =
        comp0 X' Y' Y' (RationalAlgebraAction.hom0 e.rationalIso.hom) N'.asHom :=
      RationalAlgebraAction.intertwines e.rationalIso.hom x
    exact (congrArg (fun f : Hom0 X' Y' => comp0 X' X' Y' L'.asHom f) hm).trans
      (h0.trans (congrArg (fun f : Hom0 X' Y' => comp0 X' Y' Y' f N'.asHom) hm.symm))
  have ha' : rationalBaseChangeHom a (actionAt R i x).asHom = (end0Conj I' L').asHom :=
    congrArg CategoryTheory.End.asHom (rationalBaseChangeEnd_end0Conj a I L)
  have hb' : rationalBaseChangeHom b (actionAt R j x).asHom = (end0Conj J' N').asHom :=
    congrArg CategoryTheory.End.asHom (rationalBaseChangeEnd_end0Conj b J N)
  exact (congrArg (fun f : Hom0 A' A' => comp0 A' A' B' f (homToHom0 c.hom)) ha').trans
    ((end0Conj_intertwines I' J' c t heq L' N' hf).trans
      (congrArg (fun f : Hom0 B' B' => comp0 A' B' B' (homToHom0 c.hom) f) hb'.symm))

set_option maxHeartbeats 4800000 in
/-- The comparison to an original representative is equivariant for the descended action. -/
def PolarizedCoverDescent.actionIsoAtChart {S : Bases} {K : Type} {W : K → Bases} {U : HarrisLevel D}
    {v : ∀ i, (tower (W i)).obj U} {M : DescentFamily W U v} {g : ∀ i, W i ⟶ S}
    {d : GroupScheme.Descent.Datum (coverMap D C P g) (coverAbelian D C P compatibility h htor M).toGrp}
    (R : PolarizedDescent M g d) (ρ : A →ₐ[ℚ] End0 R.abelian)
    (hρ : ∀ i, (rationalBaseChangeEnd (g i).hom.left R.abelian).comp ρ = actionAt R i)
    (i : K) : (RationalAlgebraAction.pullback (g i).hom.left).obj (RationalAlgebraAction.of R.abelian ρ) ≅
      act (M.representative i) := by
  let e := (rationalization (W i).obj.left).mapIso (atChart R i)
  apply RationalAlgebraAction.isoMk e
  intro a
  let L := (act (M.representative i)).action a
  have h' : (rationalBaseChangeEnd (g i).hom.left R.abelian (ρ a)).asHom = e.hom ≫ L.asHom ≫ e.inv :=
    congrArg (fun ψ => (ψ a).asHom) (hρ i)
  change (rationalBaseChangeEnd (g i).hom.left R.abelian (ρ a)).asHom ≫ e.hom = e.hom ≫ L.asHom
  exact (congrArg (fun f => f ≫ e.hom) h').trans (by simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id])

end CompactTateCMDescentFamily

end Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel
