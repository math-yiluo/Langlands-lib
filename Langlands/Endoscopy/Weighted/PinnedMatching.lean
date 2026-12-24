import Langlands.Endoscopy.Weighted.PinnedCentralizer
import Langlands.Endoscopy.Weighted.CommonCoverFamily

/-! # Common covers for a pinned matching -/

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

namespace Target
variable {J : PinnedLevi T E} {L : PinnedField T} {C : Correction L}
  (R : Target J C) {j : P.L.rows.regular}
  {s c h b₀ g v₀ : DiagramPinned F (SeparableClosure F)}
  {L₁ : DiagramLieData s c h b₀ g} {U₁ : DiagramReferenceCoordinates D L₁.D s.datum}

/-- One choice of matching, projection and covers. The underlying cover of
the ambient centralizer has the prescribed projection and lattice data. -/
structure Covered {J₀ : DiagramJordan D (R.point (P.L.q j.val))} (I : IntegralRepresentative C.O J₀)
    (Q : DiagramUnramified C.O I.J.ε) (U₁ : DiagramReferenceCoordinates D L₁.D s.datum)
    (q : DiagramParabolicLift L₁ v₀) where
  position : DiagramLeviPosition L₁ v₀
  matching : DiagramMatchingConstruction R.diagram R.model j I.J Q U₁ position
  projection : position.π = q.π
  lattice : position.e = q.e
  index : position.index = q.index
  covers : matching.twists.Covers T E
  refined : matching.twists.Refined

/-- Specialize the original-face construction to the pinned target. Only
the two root identifications and their compatibilities are needed on the
centralizers, and the ambient twisted charts come from the row realization. -/
theorem exists_covered
    (realize : DiagramLeviRealizationStatement.{a,b,d,e,0,0})
    (construction : DiagramMatchingConstructionStatement.{a,b,d,e,0,0})
    (coordinates : DiagramUnramifiedCoordinatesStatement.{0})
    (hc : DiagramMatchingClassesStatement.{a,b,d,e,0,0}) (hg : DiagramGeometricClassStatement.{0,0})
    (hk : DiagramCommonClassesStatement.{0})
    (hw : WaldspurgerGroupBound F D.G) (hm : DiagramRowModel R.diagram R.model j)
    (hp : D.HasPinning) (hd : HasFixedRegularDirection D.t D.α)
    (fibre : RegularDiagramFibre C.O (R.point (P.L.q j.val)))
    {J₀ : DiagramJordan D (R.point (P.L.q j.val))} (I : IntegralRepresentative C.O J₀)
    {Q : DiagramUnramified C.O I.J.ε}
    (data : ∀ z : Base J Q, Nonempty (z.direction.CentralizerData L₁ U₁))
    (H₁ : DiagramOriginalBorel T U₁) (q : DiagramParabolicLift L₁ v₀)
    (hw' : v₀.RationalChamber) (hg' : g.RationalChamber) (hs : IsQuasiSplit s.group)
    (hb : IsQuasiSplit b₀.group) (ht : U₁.θ = L₁.T.θ) (hπ : U₁.projection = L₁.T.π)
    (hr : DiagramReferenceRegular L₁ U₁ Q.coordinate.ν (R.point (P.L.q j.val))) :
    Nonempty (R.Covered (j := j) I Q U₁ q) := by
  have h := pinnedDecomposition T _ (corootCorrection T J.coroot) L
  have := h.topological
  have := h.separated
  obtain ⟨z⟩ := R.exists_base Q realize hw
  obtain ⟨A₂⟩ := data z
  obtain ⟨d, N, hπ', he, hi, ⟨covers⟩⟩ := CommonTwists.exists_matching_covers
    construction coordinates hc hg hk hw (J.position L).1 hm hp hd fibre I z.base A₂ H₁ q
    hw' hg' hs hb ht hπ hr (fun _ N => R.ambient N.matching.realization)
  obtain ⟨refined⟩ := N.twists.exists_refined hb
  exact ⟨d, N, hπ', he, hi, covers, refined⟩

end Target
end PinnedLevi
end Langlands.Endoscopy.Weighted.Unramified
