import Langlands.Endoscopy.Weighted.PinnedCompactDescent
import Langlands.Endoscopy.Weighted.DiagramBarredPinning
import Langlands.Endoscopy.Weighted.DiagramPinnedDirection
import Langlands.Endoscopy.Weighted.DiagramExistenceProof
import Langlands.Endoscopy.Weighted.DiagramRemovalProof
import Langlands.Endoscopy.Weighted.DiagramGeometricAlignmentProof
import Langlands.Endoscopy.Weighted.DiagramCommonClassesProof

/-! # Matching descent at a single integral centralizer -/

noncomputable section
open CategoryTheory AlgebraicGeometry Topology
open scoped CategoryTheory.MonObj ValuativeRel

namespace Langlands.Endoscopy.Weighted.Unramified
open GroupScheme GaloisPointComparison CharZeroLocalField LocalGalois LocalGalois.Separable
  Langlands.AlgebraicGeometry.PointTopology
open CentralizerArrangement.CoverCells.Heights.Measures
open DiagramUnramifiedCharts

attribute [local instance] diagramTopology affineGroup twistedLeviTopology PinnedField.topology
set_option maxHeartbeats 1400000
set_option maxRecDepth 4096

universe a b d e v w

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F] {D : DiagramReference F}
  {P : InducedRegular.{a,b,d,0,e,0} F}
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
  {Y : Type w} {A : TwistedSpace (rationalPoints G) Y} {U : TwistedUnit A}
  {m : D.G ⟶ G} {V : TwistedUnit P.R.space}
  {T : TwistedLeviModel A U m} {E : TwistChart U V}

local notation "Ω" => SeparableClosure F
local notation "𝔸" => CommAlgCat.of F (SeparableClosure F)

namespace PinnedLevi
open Langlands.Geometry.Building TwistedConjugacy
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open DiagramReferenceCoordinates DiagramUnramifiedAlignment
attribute [local instance] affineSource affineTarget affineEndo affineFixed

namespace GeometricTarget
open CentralProjection Nonstandard RationalLie

variable {J : PinnedLevi T E} {L : PinnedField T} {C : Correction L}
  (W : GeometricTarget J C) (j : P.L.rows.regular)

open DiagramOriginalDirection
local notation "𝔹" => GroupScheme.baseChange (algebraBaseMap F (SeparableClosure F))
local notation "𝕋" => CommGroupScheme.baseChange (algebraBaseMap F (SeparableClosure F))

variable {ε : D.H.affinePoints (CommAlgCat.of F (SeparableClosure F))}
  {Q : DiagramUnramified C.O ε} {z : Base J Q}

/-- Root and covering data at the two centralizer tori. The pinning
on the barred side uses a rational chamber. -/
structure BarredCharts (z : Base J Q) where
  s : (firstPin Q).rootDatum.Base
  t : z.direction.secondPin.rootDatum.Base
  barred : z.direction.Barred t
  c : DiagramPinned F Ω
  h : DiagramPinned F Ω
  b₀ : DiagramPinned F Ω
  v₀ : DiagramPinned F Ω
  lie : DiagramLieData (sourcePinned Q s) c h b₀ barred.group
  coord : lie.D.Y ≃ₗ[ℤ] cocharacterLattice ((𝕋).obj D.T)
  action : ∀ x, coord (diagramTwist (D := lie.D) lie.T.θ x) =
    diagramPush ((𝔹).map D.α.asIso.hom) (coord x)
  fixed : ∀ u : barred.group.datum.Y, (actualReference Q s coord lie.T.θ action).fixed Q
    (barred.comparison.e.coweightEquiv u) = lie.C.g u
  projection : (actualReference Q s coord lie.T.θ action).projection = lie.T.π
  borel : DiagramOriginalBorel T (actualReference Q s coord lie.T.θ action)
  parabolic : DiagramParabolicLift lie v₀
  upper : v₀.RationalChamber
  second : IsQuasiSplit b₀.group
  regular : DiagramReferenceRegular lie (actualReference Q s coord lie.T.θ action)
    Q.coordinate.ν (W.point (P.L.q j.val))

namespace BarredCharts
variable {W j} (R : W.BarredCharts j z)

def reference : DiagramReferenceCoordinates D R.lie.D (sourcePinned Q R.s).datum :=
  actualReference Q R.s R.coord R.lie.T.θ R.action

def centralizers : z.direction.CentralizerData R.lie R.reference :=
  R.barred.centralizers R.s R.lie R.reference
    (actualReference_endoscopic Q R.s R.coord R.lie.T.θ R.action) R.fixed

end BarredCharts

variable {J₀ : DiagramJordan D (W.point (P.L.q j.val))}
    {I : IntegralRepresentative C.O J₀} {Q₀ : DiagramUnramified C.O I.J.ε} {z₀ : Base J Q₀}

/-- Descent with the same integral centralizer that supplied the root data. -/
theorem descent_at (classes : DiagramMatchingClassesStatement.{a,b,d,e,0,0})
    (hn : D.HasRootNorms) (hp : D.HasPinning) (row : W.Row j)
    (fibre : RegularDiagramFibre C.O (W.point (P.L.q j.val)))
    (R : W.BarredCharts j z₀) :
    ∃ S : W.Descent j diagramExistence hp hp.fixedRegularDirection I Q₀ R.reference R.parabolic,
      S.base = z₀ ∧ Nonempty S.covered.matching.twists.Full := by
  have decomp := pinnedDecomposition T _ (corootCorrection T J.coroot) L
  have := decomp.topological
  have := decomp.separated
  have hw := (D.bounds_of_norms T hn).1
  have hd := hp.fixedRegularDirection
  have hm := W.model j row diagramRemoval diagramExistence hp hd fibre
  have build : DiagramMatchingConstructionStatement.{a,b,d,e,0,0} :=
    DiagramMatchingConstruction.of_components diagramCentralizerLevi diagramGeometricAlignment
      diagramGeometricClass classes diagramCommonClasses
  obtain ⟨d, ⟨N⟩, heπ, he', hi, faces⟩ := R.centralizers.matching build
    diagramUnramifiedCoordinates hw (J.position L).1 hm hp hd fibre I R.borel R.parabolic
    R.upper R.barred.chamber (source_quasiSplit Q₀ R.s) R.second rfl R.projection R.regular
  obtain ⟨N', ⟨pos⟩⟩ := exists_positioned_matching classes diagramGeometricClass diagramCommonClasses
    hw (J.position L).1 hm hp hd fibre I R.second N
  obtain ⟨F₁⟩ := faces _ N'.lower
  obtain ⟨covers⟩ := CommonTwists.exists_covers N'
    ((W.target diagramExistence hp hd).ambient N'.matching.realization) pos z₀.base
    R.centralizers R.borel F₁
  obtain ⟨refined⟩ := N'.twists.exists_refined R.second
  exact ⟨⟨z₀, R.centralizers, ⟨d, N', heπ, he', hi, covers, refined⟩, F₁, pos, hm,
    W.locus j row⟩, rfl, ⟨N'.twists.full hw⟩⟩

end GeometricTarget
end PinnedLevi
end Langlands.Endoscopy.Weighted.Unramified
