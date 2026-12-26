import Langlands.Endoscopy.Weighted.PinnedLeviDescent
import Langlands.Endoscopy.Weighted.DiagramRootEmbedding
import Langlands.Endoscopy.Weighted.FullMatchingPairs

/-! # Descent from the pinned model with the ambient bound -/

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

/-- The original pinning torus and the root table suffice for the
comparison of centers and both bounds. -/
structure ReferenceRoots (T : TwistedLeviModel A U m) : Prop where
  norms : D.HasRootNorms
  torus : let b := baseMap F (inertiaFixedField F)
          ∃ e : (CommGroupScheme.baseChange b).obj D.T ≅ T.pinning.pin.torus,
            CommGroupScheme.groupHom e.hom ≫ T.pinning.inLevi = (GroupScheme.baseChange b).map D.t

theorem ReferenceRoots.reference (R : ReferenceRoots T) : Reference T := by
  have : Mono m.hom.hom := T.isClosedSubgroup_hom.mono_overHom
  exact ⟨D.mapsCenter_of_norms R.norms m, R.torus⟩

def correctionOfRoots (J : PinnedLevi T E) (L : PinnedField T)
    (ho : DiagramPinnedOriginStatement.{0,w,0}) (R : ReferenceRoots T) : Correction L :=
  Classical.choice (J.exists_correction L ho R.reference)

namespace GeometricTarget
variable {J : PinnedLevi T E} {L : PinnedField T} {C : Correction L}
  (W : GeometricTarget J C) (j : P.L.rows.regular)

/-- Root coordinates for an unramified torsion diagram. This records
tests on the reference data before either descended face is selected. -/
structure Charts {ε : D.H.affinePoints 𝔸} (Q : DiagramUnramified C.O ε) where
  s : DiagramPinned F Ω
  c : DiagramPinned F Ω
  h : DiagramPinned F Ω
  b₀ : DiagramPinned F Ω
  g : DiagramPinned F Ω
  v : DiagramPinned F Ω
  lie : DiagramLieData s c h b₀ g
  reference : DiagramReferenceCoordinates D lie.D s.datum
  data : ∀ z : Base J Q, Nonempty (z.direction.CentralizerData lie reference)
  borel : DiagramOriginalBorel T reference
  parabolic : DiagramParabolicLift lie v
  upper : v.RationalChamber
  lower : g.RationalChamber
  first : IsQuasiSplit s.group
  second : IsQuasiSplit b₀.group
  twist : reference.θ = lie.T.θ
  projection : reference.projection = lie.T.π
  regular : DiagramReferenceRegular lie reference Q.coordinate.ν (W.point (P.L.q j.val))

/-- Both the representative change and the full rational parametrization
are retained at the original argument. -/
structure Integral (he : DiagramExistenceStatement.{0}) (hp : D.HasPinning)
    (hd : HasFixedRegularDirection D.t D.α) (J₀ : DiagramJordan D (W.point (P.L.q j.val))) where
  representative : IntegralRepresentative C.O J₀
  diagram : DiagramUnramified C.O representative.J.ε
  charts : W.Charts j diagram
  descent : W.Descent j he hp hd representative diagram charts.reference charts.parabolic
  full : descent.covered.matching.twists.Full

/-- At a compact argument the two group bounds are deduced from the
ambient model. A nonempty geometric locus supplies the regular lift. -/
theorem compact_descent
    (hJ : DiagramJordanStatement) (hw : DiagramWeylLangStatement.{0})
    (hr : DiagramRemovalStatement.{0,0}) (he : DiagramExistenceStatement.{0})
    (hu : DiagramUnramifiedStatement.{0,0})
    (realize : DiagramLeviRealizationStatement.{a,b,d,e,0,0})
    (align : DiagramGeometricAlignmentStatement.{0})
    (coordinates : DiagramUnramifiedCoordinatesStatement.{0})
    (classes : DiagramMatchingClassesStatement.{a,b,d,e,0,0}) (common : DiagramCommonClassesStatement.{0})
    (hn : D.HasRootNorms) (hp : D.HasPinning) (hd : HasFixedRegularDirection D.t D.α)
    (ht : DiagramJordan.Coordinates D) (row : W.Row j)
    (charts : ∀ J₀ : DiagramJordan D (W.point (P.L.q j.val)), ∀ I : IntegralRepresentative C.O J₀,
      ∀ Q : DiagramUnramified C.O I.J.ε, Nonempty (W.Charts j Q))
    (hc : IsCompactElement (W.point (P.L.q j.val))) :
    (W.geometric.matchingLocus j = ∅ ∧ P.locus j = ∅ ∧ IsEmpty (P.Rep j) ∧
      P.L.rows.coeff j = 0 ∧ (P.sums j).transferred = 0) ∨
    ∃ (fibre : RegularDiagramFibre C.O (W.point (P.L.q j.val)))
      (J₀ : DiagramJordan D (W.point (P.L.q j.val))), (C.O.diagramLocus J₀.ε).Nonempty ∧
        (J₀.RamifiedClass fibre (W.rational _) ∨ Nonempty (W.Integral j he hp hd J₀)) := by
  by_cases h : W.geometric.matchingLocus j = ∅
  · have h' := (W.locus j row).trans h
    exact .inl ⟨h, h', GeometricLevi.zero_of_empty j h'⟩
  obtain ⟨_, x, hx, rfl⟩ := Set.nonempty_iff_ne_empty.mpr h
  obtain ⟨k, hk⟩ := row.test x hx
  obtain ⟨fibre⟩ := W.regular _ ⟨k, x, hk⟩
  obtain ⟨hG, hH⟩ := D.bounds_of_norms T hn
  obtain ⟨J₀, h₀ | h₀⟩ := W.compact j hJ hw hr he hu hp hd hG hH ht fibre hc
  · exact .inl h₀.2
  refine .inr ⟨fibre, J₀, h₀.1, h₀.2.imp_right ?_⟩
  rintro ⟨I, ⟨Q⟩⟩
  obtain ⟨R⟩ := charts J₀ I Q
  obtain ⟨S⟩ := W.exists_descent j realize align coordinates classes common hG row hr he hp hd
    fibre I R.data R.borel R.parabolic R.upper R.lower R.first R.second R.twist R.projection R.regular
  exact ⟨I, Q, R, S, S.covered.matching.twists.full hG⟩

end GeometricTarget
end PinnedLevi
end Langlands.Endoscopy.Weighted.Unramified

