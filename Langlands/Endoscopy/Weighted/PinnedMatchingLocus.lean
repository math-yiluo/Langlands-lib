import Langlands.Endoscopy.Weighted.PinnedDiagram
import Langlands.Endoscopy.Weighted.GeometricMatchingLocus
import Langlands.Endoscopy.Weighted.JordanCentralizers

/-! # Geometric matching in a pinned rational Levi -/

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

variable {J : PinnedLevi T E} {L : PinnedField T} {C : Correction L}

/-- The rational endoscopic coordinate and the geometric meaning of a
positive diagram test. Regularity is needed only at represented arguments. -/
structure GeometricTarget (J : PinnedLevi T E) (C : Correction L) where
  point : P.L.X' → D.H.affinePoints 𝔸
  rational : ∀ y, C.Z.RationalH (point y)
  pair : ∀ k x y, P.L.U.diagram k y x → C.O.GeometricPair (point y) (J.geometric C.O x)
  regular : ∀ y, (∃ k x, P.L.U.diagram k y x) → Nonempty (RegularDiagramFibre C.O (point y))

namespace GeometricTarget
variable (W : GeometricTarget J C) (j : P.L.rows.regular)

def geometric : GeometricLevi P (J.originChart L) C.O where
  coordinates := J.coordinates C.compatible
  target := W.point
  source_rational := J.rational C.compatible
  target_rational := W.rational
  pair := W.pair

/-- Recover the frames for the original diagram test from the two
centralizers in the reference tori. -/
def target (he : DiagramExistenceStatement.{0}) (hp : D.HasPinning)
    (hd : HasFixedRegularDirection D.t D.α) : Target J C where
  point := W.point
  rational := W.rational
  joins := (W.geometric.diagram he diagramGeometricClass hp hd W.regular).frame

/-- Completeness of the original row and the description of its neutral
subgroups. The matching relation here is just the geometric torus equation. -/
structure Row : Prop where
  complete : ∀ x, C.O.GeometricPair (W.point (P.L.q j.val)) (J.geometric C.O x) →
    P.L.incl x ∈ P.locus j
  test : ∀ x, C.O.GeometricPair (W.point (P.L.q j.val)) (J.geometric C.O x) →
    ∃ k, P.L.U.diagram k (P.L.q j.val) x
  neutral : ∀ x, C.O.GeometricPair (W.point (P.L.q j.val)) (J.geometric C.O x) →
    ∃ S, IsGeometricTorusPart (space T) (J.geometric C.O x) S ∧
      P.L.U.neutral (P.L.P.ad x) = (S.comap (twistRationalMap F D.G)).map J.group.toMulEquiv.toMonoidHom

theorem locus (h : W.Row j) : P.locus j = W.geometric.matchingLocus j := by
  refine Set.Subset.antisymm (W.geometric.locus_subset j) ?_
  rintro _ ⟨x, hx, rfl⟩
  exact h.complete x hx

theorem model (h : W.Row j) (hr : DiagramRemovalStatement.{0,0})
    (he : DiagramExistenceStatement.{0}) (hp : D.HasPinning) (hd : HasFixedRegularDirection D.t D.α)
    (fibre : RegularDiagramFibre C.O (W.point (P.L.q j.val))) :
    DiagramRowModel (W.target he hp hd).diagram (W.target he hp hd).model j := by
  apply ((W.target he hp hd).diagram.rowModel_iff _ j hr he hp hd fibre).mpr
  refine ⟨W.locus j h, fun x => ⟨h.test x, ?_⟩, h.neutral⟩
  rintro ⟨k, hk⟩
  exact W.pair k x _ hk

/-- Exclusion in the actual ambient twisted unit of the pinned chart. -/
theorem noncompact (hn : ¬ IsCompactElement (W.point (P.L.q j.val))) :
    (∀ x, C.O.GeometricPair (W.point (P.L.q j.val)) (J.geometric C.O x) →
      ∀ g, P.R.space.conj g (P.L.incl x) ∉ P.R.coset) ∧
    (∀ k, (P.sums j).integral k = 0) ∧ (P.sums j).transferred = 0 := by
  have h := pinnedDecomposition T _ (corootCorrection T J.coroot) L
  have := h.topological
  have := h.separated
  exact ⟨fun x hx => W.geometric.misses_of_noncompact j hn _ ⟨x, hx, rfl⟩,
    W.geometric.zero_of_noncompact j hn⟩

/-- Split at the torsion diagram before testing for an unramified neutral
centralizer. The integral case retains the change of representative. -/
theorem compact (hJ : DiagramJordanStatement) (hw : DiagramWeylLangStatement.{0})
    (hr : DiagramRemovalStatement.{0,0}) (he : DiagramExistenceStatement.{0})
    (hu : DiagramUnramifiedStatement.{0,0}) (hp : D.HasPinning)
    (hd : HasFixedRegularDirection D.t D.α) (hG : WaldspurgerGroupBound F D.G)
    (hH : letI : IsAffineHom D.H.X.hom := D.redH.isAffineHom
          WaldspurgerGroupBound F D.H)
    (ht : DiagramJordan.Coordinates D) (fibre : RegularDiagramFibre C.O (W.point (P.L.q j.val)))
    (hc : IsCompactElement (W.point (P.L.q j.val))) :
    ∃ Q : DiagramJordan D (W.point (P.L.q j.val)),
      (C.O.diagramLocus Q.ε = ∅ ∧ W.geometric.matchingLocus j = ∅ ∧ P.locus j = ∅ ∧
        IsEmpty (P.Rep j) ∧ P.L.rows.coeff j = 0 ∧ (P.sums j).transferred = 0) ∨
      ((C.O.diagramLocus Q.ε).Nonempty ∧
        (Q.RamifiedClass fibre (W.rational _) ∨
          ∃ I : IntegralRepresentative C.O Q, Nonempty (DiagramUnramified C.O I.J.ε))) := by
  obtain ⟨⟨Q⟩, -⟩ := hJ C.Z _ (W.rational _) hc fibre.endoscopic
  refine ⟨Q, ?_⟩
  by_cases hε : C.O.diagramLocus Q.ε = ∅
  · exact .inl ⟨hε, W.geometric.empty_of_no_diagram j he hp hd fibre Q hε⟩
  refine .inr ⟨Set.nonempty_iff_ne_empty.mpr hε, ?_⟩
  rcases Q.alternatives fibre (W.rational _) hH ht hw hr he diagramGeometricClass hp hd with h | hI
  · exact .inl h
  obtain ⟨I⟩ := hI
  exact .inr ⟨I, hu (D := D) hG hd C.O I.J.ε I.unit I.J.torsion (I.J.rational_part I.rational)⟩

end GeometricTarget
end PinnedLevi
end Langlands.Endoscopy.Weighted.Unramified
