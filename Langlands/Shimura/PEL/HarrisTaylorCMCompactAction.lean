import Langlands.Shimura.PEL.HarrisTaylorCMCompactActionCharts

/-! # The rational algebra action on the descended Harris CM abelian scheme -/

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

local notation "actionAt" => PolarizedCoverDescent.actionAtChart D C P compatibility h htor

omit [IsCMField F] [IsScalarTower ℚ F A] in
private theorem injective_chartEnd {S : Bases} {K : Type} {W : K → Bases}
    (G0 : ConnectedGeometricPointHomFaithfulnessStatement.{0}) (g : ∀ i, W i ⟶ S)
    (B : AbelianScheme S.obj.left) (i : K) :
    Function.Injective (rationalBaseChangeEnd (g i).hom.left B) := by
  let z := Classical.arbitrary (HarrisGeometricPoint (W i).obj.left)
  have hbase : Function.Injective (rationalBaseChangeHom (g i).hom.left (A := B) (B := B)) :=
    rationalBaseChangeHom_injective_of_geometricPoint G0 S.property.torsionUnits (g i).hom.left z.hom B B
  intro r t he
  exact CategoryTheory.End.ext (hbase (congrArg
    (fun e : End0 ((AbelianScheme.baseChange (g i).hom.left).obj B) => e.asHom) he))

set_option maxHeartbeats 2400000 in
private theorem matching_chartActions
    {S : Bases} {K : Type} {W : K → Bases} {U : HarrisLevel D}
    {v : ∀ i, (tower (W i)).obj U} {M : DescentFamily W U v} (g : ∀ i, W i ⟶ S)
    (hv : Presieve.Arrows.Compatible ((connectedClasses).flip.obj U) g v)
    (G0 : ConnectedGeometricPointHomFaithfulnessStatement.{0}) (hRigid : rigidity U)
    (het : ∀ i, Etale (g i).hom.left)
    (R : PolarizedDescent M g (datum M g hv G0 hRigid het)) :
    ∀ (i j : K) (T : Scheme.{0}) [IsLocallyNoetherian T] [ConnectedSpace T]
      (a : T ⟶ (W i).obj.left) (b : T ⟶ (W j).obj.left)
      (hab : a ≫ (g i).hom.left = b ≫ (g j).hom.left) (x : A),
      comp0 _ _ _ (rationalBaseChangeHom a (actionAt R i x).asHom)
        (homToHom0 (baseChangeSquareIso (g i).hom.left (g j).hom.left a b hab R.abelian).hom) =
      comp0 _ _ _ (homToHom0 (baseChangeSquareIso (g i).hom.left (g j).hom.left a b hab R.abelian).hom)
        (rationalBaseChangeHom b (actionAt R j x).asHom) := by
  intro i j T _ _ a b hab x
  exact PolarizedCoverDescent.actionAtChart_compatible D C P compatibility h htor
    dualityNaturality polarizationStability (M := M) g hv G0 hRigid het R a b hab x

set_option maxHeartbeats 1200000 in
private theorem nonempty_descendedAction
    {S : Bases} {K : Type} {W : K → Bases} {U : HarrisLevel D}
    {v : ∀ i, (tower (W i)).obj U} {M : DescentFamily W U v} (g : ∀ i, W i ⟶ S)
    (hv : Presieve.Arrows.Compatible ((connectedClasses).flip.obj U) g v)
    (G0 : ConnectedGeometricPointHomFaithfulnessStatement.{0}) (hRigid : rigidity U)
    (het : ∀ i, Etale (g i).hom.left)
    (R : PolarizedDescent M g (datum M g hv G0 hRigid het))
    (GH : ConnectedEtaleRationalHomDescentStatement.{0})
    (hcov : ∀ x : S.obj.left, ∃ (i : K) (y : (W i).obj.left), (g i).hom.left y = x) :
    Nonempty {ρ : A →ₐ[ℚ] End0 R.abelian //
      ∀ i, (rationalBaseChangeEnd (g i).hom.left R.abelian).comp ρ = actionAt R i} := by
  let : ∀ i : K, IsLocallyNoetherian (W i).obj.left := fun i => (W i).property.locallyNoetherian
  let : ∀ i : K, ConnectedSpace (W i).obj.left := fun i => (W i).property.connected
  let i := (hcov (Classical.arbitrary S.obj.left)).choose
  let ψ (k : K) := PolarizedCoverDescent.actionAtChart D C P compatibility h htor
    (S := S) (K := K) (W := W) (U := U) (v := v) (M := M) (g := g) R k
  let sol := descendRationalAlgebraAction GH S.obj.left S.property.torsionUnits (K := K)
    (W := fun k => (W k).obj.left) (fun k => (g k).hom.left) het hcov R.abelian (D := A)
    ψ (matching_chartActions D C P compatibility h htor dualityNaturality polarizationStability
      (S := S) (K := K) (W := W) (U := U) (v := v) (M := M) g hv G0 hRigid het R)
    i (injective_chartEnd D C P G0 g R.abelian i)
  exact ⟨sol⟩

set_option maxHeartbeats 1200000 in
/-- Choose the descended rational action together with its equations on the charts. -/
def PolarizedCoverDescent.descendAction
    {S : Bases} {K : Type} {W : K → Bases} {U : HarrisLevel D}
    {v : ∀ i, (tower (W i)).obj U} {M : DescentFamily W U v} (g : ∀ i, W i ⟶ S)
    (hv : Presieve.Arrows.Compatible ((connectedClasses).flip.obj U) g v)
    (G0 : ConnectedGeometricPointHomFaithfulnessStatement.{0}) (hRigid : rigidity U)
    (het : ∀ i, Etale (g i).hom.left)
    (R : PolarizedDescent M g (datum M g hv G0 hRigid het))
    (GH : ConnectedEtaleRationalHomDescentStatement.{0})
    (hcov : ∀ x : S.obj.left, ∃ (i : K) (y : (W i).obj.left), (g i).hom.left y = x) :
    {ρ : A →ₐ[ℚ] End0 R.abelian //
      ∀ i, (rationalBaseChangeEnd (g i).hom.left R.abelian).comp ρ = actionAt R i} :=
  Classical.choice (nonempty_descendedAction D C P compatibility h htor
    dualityNaturality polarizationStability (M := M) g hv G0 hRigid het R GH hcov)

end CompactTateCMDescentFamily

end Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel
