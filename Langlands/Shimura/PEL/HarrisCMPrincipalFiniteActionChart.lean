import Langlands.Shimura.PEL.HarrisGraphBoundedCMAction
import Langlands.Shimura.PEL.HarrisCMPrincipalGraphLabels
import Langlands.Shimura.PEL.HarrisCMCompatibleMarkingLocus

/-! # Finiteness of compatible clopen loci on ordinary Harris action charts -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite Filter TopologicalSpace
open scoped CategoryTheory.MonObj TensorProduct

set_option autoImplicit false
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true
set_option backward.defeqAttrib.useBackward false
set_option quotPrecheck false

namespace Langlands.Shimura.PEL.HarrisPolarizedWeilLevel.PrincipalFiniteActionChart

open NumberField _root_.Algebra Langlands.AbelianScheme
open Langlands.AbelianScheme.PolarizedFiniteLevel
open Langlands.AlgebraicGeometry Langlands.AlgebraicGeometry.Picard
open Langlands.GroupScheme.Cartier
open Langlands.GroupScheme.Tate (Index)
open HarrisTaylorCMWeilLevel (HarrisGeometricPoint)

variable {E F A : Type}
    [Field E] [NumberField E] [IsTotallyReal E]
    [Field F] [NumberField F] [IsTotallyComplex F]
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
    (h : Global.RationalProfiniteIntegerAdeleComparison)
    {R : Type} [CommRing R] [IsNoetherianRing R] (p : Spec (.of R) ⟶ Spec (.of F))
    {d : ℕ} (m : Index (fun _ => True))
    (a : Datum P (Spec (.of R)) (Module.finrank ℚ E * n ^ 2) d m.val)
    {M : a.abelian.X.left.Modules} (G : ProjectiveEndomorphismGraphPieces a.abelian M)

local notation "S" => Spec (CommRingCat.of R)
local notation "basisO" => D.harrisHodgePELIntegralBasis C
local notation "O" => D.harrisHodgePELIntegralOrder C
local notation "W" => a.dualWitness
local notation "lam" => a.polarization
local notation "E₀" => G.scheme

local instance : IsSeparated (E₀).hom := G.separated
local instance : LocallyOfFiniteType (E₀).hom := G.locallyOfFiniteType

local notation "eE" => Functor.isoWhiskerLeft (locallyNoetherianTestInclusion S).op
  G.comparisonAllTests
local notation "Z" => harrisIntegralCMClosedActionLocus D C P p a.abelian W lam E₀ eE
local notation "Tests" => ObjectProperty.FullSubcategory
  (fun T : Over (Spec (CommRingCat.of R)) => IsLocallyNoetherian T.left)

section GeometricMarking

variable {K : Type} [Field K] (s : Spec (.of K) ⟶ Spec (.of R))

private abbrev fieldTest : Tests :=
  ⟨Over.mk s, inferInstanceAs (IsLocallyNoetherian (Spec (CommRingCat.of K)))⟩

local notation "TK" => fieldTest s

private local instance : QuasiSeparatedSpace (Over.mk s).left :=
  inferInstanceAs (QuasiSeparatedSpace (Spec (CommRingCat.of K)))

private noncomputable abbrev classifiedAction (f : Over.mk s ⟶ Z) :=
  harrisIntegralCMClosedActionLocusFullHomEquiv D C P p a.abelian W lam E₀ eE TK f

end GeometricMarking

open CompatibleMarkingLocus

local notation "openOf" U:max => (show (Z).left.Opens from (U).toOpens)
local notation "chart" U:max => clopenChart D C P p m a E₀ eE U
local notation "ιU" U:max => clopenInclusion D C P p m a E₀ eE U
local notation "good" => compatibleMarkingLocus D C P compatibility h p m a E₀ eE

private def geomLift {K : Type} [Field K] {T : Over (Spec (CommRingCat.of R))}
    (j : Spec (.of K) ⟶ T.left) : Over.mk (j ≫ T.hom) ⟶ T :=
  Over.homMk j rfl

variable (eM : M ≅ a.cubicBundle.obj)
    (htor : TorsionFiniteEtaleStatement.{0})
    (hD : D.IsDivision) (hd : 0 < d)
    (hdUniform : HarrisPrimitiveOrdinaryDegreeUniform D C P compatibility h d)

include eM hD hd hdUniform in
private theorem geometricGraphSectionRank_eventually_eq {K : Type} [Field K] [IsAlgClosed K]
    (s : Spec (.of K) ⟶ S) (f : Over.mk s ⟶ Z)
    (hv : GeometricMarkingCompatible D C P compatibility h p m a E₀ eE s f)
    (pol : O → Polynomial ℚ)
    (hpol : HarrisPrimitiveCubicGraphPolynomialUniform D C P compatibility h
      (Module.finrank ℚ E * n ^ 2) pol)
    (i : Fin (Module.finrank ℤ O)) :
    ∀ᶠ l : ℕ in atTop,
      (ProjectiveEndomorphismGraphPieces.fibreGraphSectionRank (L := M) s
        ((GraphBoundedCMAction.actionOf D C P R p a.abelian G W lam (fieldTest s) f)
          (basisO i)).asHom K (RingHom.id K) l : ℚ) = (pol (basisO i)).eval (l : ℚ) := by
  let α := classifiedAction D C P p m a G s f
  let φ : F →+* K := ((Scheme.ΓSpecIso (.of F)).inv ≫
    (s ≫ p).appTop ≫ (Scheme.ΓSpecIso (.of K)).hom).hom
  let : CharZero K := charZero_of_injective_ringHom φ.injective
  have hz : ((basisO i : O) : A) ≠ 0 := by
    intro hz
    exact (basisO).ne_zero i (Subtype.ext hz)
  dsimp only [GeometricMarkingCompatible, harrisOrdinaryJointMarkingCompatible] at hv
  dsimp only [GraphBoundedCMAction.actionOf]
  refine (eventually_gt_atTop (0 : ℕ)).mono ?_
  intro l hl
  have heq := harrisOrdinaryJointAction_fibreGraphSectionRank_eq D C P compatibility h p m a
    eM s α.val α.property hD hd hdUniform hv pol hpol (basisO i) hz l hl
  with_reducible_and_instances exact heq

include eM htor hD hd hdUniform in
/-- A clopen of the joint action scheme whose geometric points have compatible
markings is finite over the ordinary affine chart. -/
theorem isFinite_clopenChart (U : Clopens (Z).left)
    (hU : ∀ (K : Type) [Field K] [IsAlgClosed K] (j : Spec (.of K) ⟶ (chart U).left),
      GeometricMarkingCompatible D C P compatibility h p m a E₀ eE
        (j ≫ (chart U).hom) (geomLift j ≫ ιU U)) :
    IsFinite (chart U).hom := by
  obtain ⟨pol, hpol⟩ := exists_harrisPrimitiveCubicGraphPolynomialUniform D C P
    compatibility h htor (Module.finrank ℚ E * n ^ 2)
  let polys (i : Fin (Module.finrank ℤ O)) := pol (basisO i)
  let j₀ := ιU U
  obtain ⟨k, hk⟩ := GraphBoundedCMAction.factors_of_geometric_graphPolynomials D C P R p
    a.abelian G W lam polys (chart U) j₀ (by
      intro K _ _ j i
      have heq := geometricGraphSectionRank_eventually_eq D C P compatibility h p m a G
        eM hD hd hdUniform (j ≫ (chart U).hom) (geomLift j ≫ j₀) (hU K j) pol hpol i
      exact heq)
  let q := GraphBoundedCMAction.inclusion D C P R p a.abelian G W lam polys
  have : IsClosedImmersion j₀.left := by
    change IsClosedImmersion (openOf U).ι
    apply IsClosedImmersion.of_isPreimmersion
    rw [Scheme.Opens.range_ι]
    exact U.isClosed
  let : Mono q.left := Over.mono_left_of_mono q
  have hkl : k.left ≫ q.left = j₀.left := congrArg Over.Hom.left hk
  have : IsClosedImmersion (k.left ≫ q.left) := hkl.symm ▸ inferInstance
  have : IsClosedImmersion k.left := IsClosedImmersion.of_comp k.left q.left
  rw [← Over.w k]
  infer_instance

/-- The actual scheme of compatible marked actions on the affine chart. -/
def markingChart : Over S := chart good

variable (dualityNaturality : DualAbelianBaseChangeNaturalityStatement.{0})
    (U : FiniteAdelicScalarExtensionLevel A A (D.harrisHodgePELForm C))
    (hU : U.toSubgroup = harrisIntegralAdeleCongruence D C m.val)

set_option maxRecDepth 4096 in
include dualityNaturality htor hU in
/-- In the division case the scheme of compatible marked actions on the
ordinary affine chart is finite over that chart. -/
theorem isFinite_compatibleMarkingLocus (eM : M ≅ a.cubicBundle.obj)
    (hD : D.IsDivision) (hd : 0 < d)
    (hdUniform : HarrisPrimitiveOrdinaryDegreeUniform D C P compatibility h d) :
    IsFinite (markingChart D C P compatibility h p m a G).hom := by
  refine isFinite_clopenChart D C P compatibility h p m a G eM htor hD hd hdUniform good ?_
  intro K _ _ j
  exact (geometricMarkingCompatible_iff_mem D C P compatibility h p m a E₀ eE
    dualityNaturality htor U hU (j ≫ (chart good).hom) (geomLift j ≫ ιU good)).mpr
    (j (IsLocalRing.closedPoint K)).property


/-- The affine chart's natural comparison with the same marked action functor. -/
def markingChartIso :
    (locallyNoetherianTestInclusion S).op ⋙ uliftYoneda.{0}.obj
      (markingChart D C P compatibility h p m a G) ≅
    (harrisOrdinaryMarkedActionSubfunctor D C P p m a compatibility h dualityNaturality).toFunctor :=
  compatibleMarkingLocusIso D C P compatibility h p m a E₀ eE dualityNaturality htor U hU

end Langlands.Shimura.PEL.HarrisPolarizedWeilLevel.PrincipalFiniteActionChart
