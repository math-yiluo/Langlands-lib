import Langlands.Endoscopy.Weighted.DiagramPositionTests
import Langlands.Endoscopy.Weighted.DiagramEndoscopicCut
import Langlands.Endoscopy.Weighted.DiagramCompactTorusProof
import Langlands.GroupScheme.Reductive.GeometricRootDatumComparison

/-! # Endoscopic root pairs on the reference torus of an unramified diagram -/
noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj ValuativeRel
namespace Langlands.Endoscopy.Weighted
open GroupScheme GaloisPointComparison Nonstandard
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000
set_option maxRecDepth 3000

attribute [local instance] twistedLeviTopology

universe v w z

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F]
  {D : DiagramReference F} {Z : DiagramCentralCocycle D} {X : Type v}
  {B : TwistedSpace (D.G.affinePoints (CommAlgCat.of F (SeparableClosure F))) X}
  {O : DiagramOrigin Z B} {ε : D.H.affinePoints (CommAlgCat.of F (SeparableClosure F))}
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
  {Y : Type w} {A : TwistedSpace (rationalPoints G) Y} {U : TwistedUnit A}
  {iM : D.G ⟶ G} {T : TwistedLeviModel A U iM}
  {H : Type z} [Group H] [TopologicalSpace H] {r : rationalPoints G →* H} {j : Y → H}
  {Q : DiagramUnramified O ε} {P : CentralizerPoint T r j}

local notation "Ω" => SeparableClosure F
local notation "β" => algebraBaseMap F (SeparableClosure F)
local notation "𝔹" => GroupScheme.baseChange (algebraBaseMap F (SeparableClosure F))
local notation "𝕋" => CommGroupScheme.baseChange (algebraBaseMap F (SeparableClosure F))

namespace DiagramOriginalDirection
attribute [local instance] affineEndo finiteEndo finiteAmbient
local instance affineH (D : DiagramReference F) : IsAffineHom D.H.X.hom := D.redH.isAffineHom
local instance finiteH (D : DiagramReference F) : LocallyOfFiniteType D.H.X.hom := by
  have := D.redH.smooth
  infer_instance

/-- The full endoscopic datum on the reference torus. -/
def referencePin (D : DiagramReference F) : GaloisPinningData F Ω D.H :=
  GaloisPinningData.ofSplittingField D.redH D.U D.u D.maxU Ω
    (GaloisPinningData.isSplitTorus_separableClosure _ D.maxU.1)

def referencePairs (D : DiagramReference F) :
    Set (characterLattice ((𝕋).obj D.U) × cocharacterLattice ((𝕋).obj D.U)) :=
  Set.range fun k => ((referencePin D).rootDatum.root k, (referencePin D).rootDatum.coroot k)

variable (Q)

/-- Ambient pinning on the torus already placed in the first centralizer. -/
def ambientPin : GaloisPinningData F Ω D.H :=
  GaloisPinningData.ofSplittingField D.redH Q.pair.B (Q.pair.b ≫ Q.pair.k) Q.pair.maxB Ω
    (GaloisPinningData.isSplitTorus_separableClosure _ Q.pair.maxB.1)

local notation "i₀" => CategoryTheory.Functor.map (𝔹) (Q.pair.b ≫ Q.pair.k)
local notation "b₀" => Functor.obj (𝕋) Q.pair.B
local notation "u₀" => Functor.obj (𝕋) D.U
local notation "a₀" => ambientPin Q
local notation "r₀" => referencePin D

/-- The ordinary adjoint action becomes the inner action of the torus point. -/
theorem adjoint_eq_inner :
    (𝔹).map Q.pair.adj.asIso.hom = (((𝔹).obj D.H).innerIso
      (rationalPoints.map (i₀) ((baseChangeCoeffEquiv F Ω Q.pair.B.toGrp).symm Q.pair.e))).hom := by
  apply DiagramCompactTorusProof.ext_points (a₀).isConnectedReductive (a₀).isConnectedReductive
  intro x
  apply (baseChangeCoeffEquiv F Ω D.H).injective
  rw [rationalPoints_map_innerIso]
  let y := rationalPoints.map (i₀) ((baseChangeCoeffEquiv F Ω Q.pair.B.toGrp).symm Q.pair.e)
  change _ = baseChangeCoeffEquiv F Ω D.H (y * x * y⁻¹)
  unfold y
  rw [map_mul, map_mul, map_inv, baseChangeCoeffEquiv_map,
    baseChangeCoeffEquiv_map, MulEquiv.apply_symm_apply, Q.pair.epsilon, Q.pair.acts]

/-- The simultaneous transport of a root and its coroot to the reference torus. -/
def toReferencePair : (characterLattice (b₀) × cocharacterLattice (b₀)) ≃
    (characterLattice (u₀) × cocharacterLattice (u₀)) :=
  Equiv.prodCongr (characterLattice.congr Q.pair.d).toEquiv
    (cocharacterLattice.congr Q.pair.d).toEquiv

theorem ambient_image : toReferencePair Q '' Set.range (fun j =>
    ((a₀).rootDatum.root j, (a₀).rootDatum.coroot j)) = referencePairs D := by
  let f := ((𝔹).obj D.H).innerIso (GeometricLie.sectionOver Ω
    (D.Hsc.affinePointsTarget (D.l ≫ D.j) (CommAlgCat.of F Ω) Q.pair.h))
  have h : (i₀) ≫ f.hom = CommGroupScheme.groupHom Q.pair.d.hom ≫ (𝔹).map D.u :=
    Eq.symm Q.pair.conjH
  obtain ⟨e, hw, hc⟩ := exists_rootDatumEquiv_of_torusCompatibleIso
    (a₀).isConnectedReductive (r₀).isConnectedReductive (a₀).isSplitTorus (r₀).isSplitTorus
    (a₀).isMaximalTorus (r₀).isMaximalTorus f Q.pair.d h (a₀).isRootDatum (r₀).isRootDatum
  have key (k : (r₀).rootIndex) : toReferencePair Q
      ((a₀).rootDatum.root (e.indexEquiv k), (a₀).rootDatum.coroot (e.indexEquiv k)) =
      ((r₀).rootDatum.root k, (r₀).rootDatum.coroot k) := by
    apply Prod.ext
    · change Q.pair.d.inv ≫ (a₀).rootDatum.root (e.indexEquiv k) = (r₀).rootDatum.root k
      rw [← RootPairing.Hom.root_weightMap_apply _ _ k e.toHom, hw, Iso.inv_hom_id_assoc]
    · change (a₀).rootDatum.coroot (e.indexEquiv k) ≫ Q.pair.d.hom = (r₀).rootDatum.coroot k
      rw [← hc, RootPairing.Hom.coroot_coweightMap_apply, Equiv.symm_apply_apply]
  apply Set.Subset.antisymm
  · rintro _ ⟨_, ⟨j, rfl⟩, rfl⟩
    obtain ⟨k, rfl⟩ := e.indexEquiv.surjective j
    exact ⟨k, (key k).symm⟩
  · rintro _ ⟨k, rfl⟩
    exact ⟨_, ⟨e.indexEquiv k, rfl⟩, key k⟩

private abbrev initBase (Q : DiagramUnramified O ε) := (firstPin Q).base
local notation "M₀" => DiagramPinned.datum (sourcePinned Q (initBase Q))

theorem actual_cut : Set.range (fun j => ((M₀).datum.root j, (M₀).datum.coroot j)) =
    {p ∈ Set.range (fun k => ((a₀).rootDatum.root k, (a₀).rootDatum.coroot k)) |
      (Barred.evaluation Q p.1).toMul = 1} := by
  exact DiagramEndoscopicCut.inner_pairs (a₀).isConnectedReductive (a₀).isSplitTorus
    (i₀) (a₀).isMaximalTorus ((𝔹).map Q.pair.b) ((𝔹).map Q.pair.k)
    ((𝔹).map_comp Q.pair.b Q.pair.k).symm
    ((baseChangeCoeffEquiv F Ω Q.pair.B.toGrp).symm Q.pair.e)
    (Q.pair.neutral.baseChange (β)) (adjoint_eq_inner Q)
    (a₀).isRootDatum (firstPin Q).isRootDatum

variable {Q} (V : DiagramOriginalDirection Q P) (E : DiagramOriginalPinning T)

/-- The root and coroot formula for the full endoscopic group in reference coordinates. -/
def AmbientPairs (s : E.datum.Y →+ Additive ℂˣ) : Prop :=
  toReferencePair Q '' (V.initialLattice E).endoscopicPairs s = referencePairs D

variable {V E} {s : E.datum.Y →+ Additive ℂˣ}

theorem AmbientPairs.first (h : V.AmbientPairs E s) :
    (V.initialLattice E).FirstPairs (Barred.evaluation Q) s := by
  apply ((V.initialLattice E).firstPairs_iff_cut _ _).mpr
  have he := Set.image_injective.mpr (toReferencePair Q).injective (h.trans (ambient_image Q).symm)
  rw [he]
  exact actual_cut Q

def AmbientPairs.tests (h : V.AmbientPairs E s)
    {gamma : D.H.affinePoints (CommAlgCat.of F (SeparableClosure F))}
    (hs : E.Signed (V.targetPinned V.secondPin.base).datum
      ((E.refCoords Q (initBase Q)).fixed Q) Q.coordinate.ν gamma) : V.RootTests E gamma :=
  ⟨s, h.first, hs⟩

end DiagramOriginalDirection
end Langlands.Endoscopy.Weighted
