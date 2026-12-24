import Langlands.Endoscopy.Weighted.DiagramCentralProjection
import Langlands.Endoscopy.Weighted.DiagramAmbientRestriction
import Langlands.GroupScheme.Dynamic.PresentationComparison
import Langlands.GroupScheme.Reductive.PinnedRootFixedness
import Langlands.GroupScheme.Reductive.SplitBorelCell

/-! # The original Borel and the direction of the descended Levi -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj ValuativeRel

namespace Langlands.Endoscopy.Weighted

open GroupScheme GaloisPointComparison Nonstandard

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000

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

variable {R S : BasedDatum.{0,0,0}}

/-- A pinning in the original ambient group using the reference torus.
Its positive Borel lies in the prescribed original parabolic. -/
structure DiagramOriginalBorel (T : TwistedLeviModel A U iM)
    (C : DiagramReferenceCoordinates D R S) where
  pin : SplitPinning (baseChanged F Ω G)
  chart : (𝕋).obj D.T ≅ pin.torus
  torus : CommGroupScheme.groupHom chart.hom ≫ pin.inclusion =
    (𝔹).map D.t ≫ (𝔹).map iM
  index : R.I ≃ pin.rootIndex
  based : ∀ i, i ∈ R.simple ↔ index i ∈ pin.base.support
  roots : ∀ i y, R.datum.root' i y = latticePairing pin.torus
    (pin.rootDatum.root (index i)) (C.source y ≫ chart.hom)
  contained : Dynamic.parabolic pin.positiveGm ≤
    (SubgroupFunctor.range ((GroupScheme.baseChange (Spec.algebraMap ↥𝒪[F] F)).map T.p ≫
      T.ambient.genericIso.hom)).baseChange β

namespace DiagramOriginalDirection

variable (V : DiagramOriginalDirection Q P) {C : DiagramReferenceCoordinates D R S}

/-- The conjugation into the reference torus fixes the direction in the
original Levi because this cocharacter is central there. -/
theorem reference (C : DiagramReferenceCoordinates D R S) :
    CommGroupScheme.groupHom (C.source
      (C.fixed Q (cocharacterLattice.baseChange β Q.torus.W V.x))) ≫ (𝔹).map D.t =
      Dynamic.baseChangeCocharacter β
        (CommGroupScheme.groupHom V.x ≫ Q.torus.w ≫ Q.pair.s) := by
  let y := cocharacterLattice.baseChange β Q.torus.W V.x
  have he : C.source (C.fixed Q y) =
      diagramPush ((𝔹).map Q.torus.w ≫ CommGroupScheme.groupHom Q.pair.c.hom) y :=
    C.source.apply_symm_apply _
  rw [he]
  change (CommGroupScheme.groupHom y ≫ (𝔹).map Q.torus.w ≫
    CommGroupScheme.groupHom Q.pair.c.hom) ≫ (𝔹).map D.t = _
  have hc := (V.central.baseChange β).comp (Gm.baseChangeIso β).inv
  have hg := Q.pair.conjG
  unfold GeometricLie.ConjugatesTori at hg
  rw [Category.assoc, Category.assoc, hg]
  dsimp only [y]
  rw [cocharacterLattice.groupHom_baseChange_dynamic]
  refine Eq.trans ?_ (hc.comp_innerIso_hom (GeometricLie.sectionOver Ω
    (D.C.affinePointsTarget (D.p ≫ D.i ≫ D.incl) (CommAlgCat.of F Ω) Q.pair.g₀)))
  simp only [Dynamic.baseChangeCocharacter, Functor.map_comp, Category.assoc]

/-- In the original pinning, the geometric direction defines precisely
the base change of the given parabolic. -/
theorem pinned_parabolic (E : DiagramOriginalBorel T C) :
    Dynamic.parabolic (CommGroupScheme.groupHom
        (C.source (C.fixed Q (cocharacterLattice.baseChange β Q.torus.W V.x)) ≫ E.chart.hom) ≫
          E.pin.inclusion) =
      (SubgroupFunctor.range ((GroupScheme.baseChange (Spec.algebraMap ↥𝒪[F] F)).map T.p ≫
        T.ambient.genericIso.hom)).baseChange β := by
  let y := C.source (C.fixed Q (cocharacterLattice.baseChange β Q.torus.W V.x))
  change Dynamic.parabolic ((CommGroupScheme.groupHom y ≫ CommGroupScheme.groupHom
    E.chart.hom) ≫ E.pin.inclusion) = _
  rw [Category.assoc, E.torus, ← Category.assoc, V.reference,
    ← Dynamic.baseChangeCocharacter_comp_hom, Dynamic.parabolic_baseChange]
  rw [← Q.torus.square, Category.assoc, Category.assoc, ← V.square,
    ← Category.assoc Q.torus.a, ← Category.assoc, V.parabolic]

/-- The chamber inequality follows from containment of the original Borel. -/
theorem dominant (E : DiagramOriginalBorel T C) :
    ∀ i ∈ R.simple, 0 ≤ R.datum.root' i
      (C.fixed Q (cocharacterLattice.baseChange β Q.torus.W V.x)) := by
  intro i hi
  rw [E.roots]
  have h := E.contained
  rw [← V.pinned_parabolic E] at h
  have := E.pin.isConnectedReductive.smooth
  apply RelativeRoot.nonnegative_rootSupport_of_parabolic_le E.pin.isSplitTorus E.pin.inclusion
    E.pin.positiveCocharacter _ h _ (E.pin.root_mem_relativeRoots (E.index i))
  exact ((E.pin.latticePairing_root_positiveCocharacter_pos_iff _).mpr
    (E.pin.base.isPos_of_mem_support ((E.based i).mp hi))).le

variable {m a h b g : DiagramPinned F (SeparableClosure F)}
  {L : DiagramLieData m a h b g} {C₀ : DiagramReferenceCoordinates D L.D m.datum}

/-- Supply the cocharacter, dominance, centrality and Levi conditions
for the restriction of the two geometric comparisons. -/
def restriction (E : DiagramOriginalBorel T C₀) (charts : DiagramUnramifiedCharts Q L C₀)
    (left : (𝔹).obj m.group ≅ (𝔹).obj Q.pair.E) (innerLeft : DiagramInnerComparison left)
    (source : m.pin.toSplitPinning.inclusion ≫ left.hom = charts.source)
    (right : (𝔹).obj P.D ≅ (𝔹).obj g.group) (innerRight : DiagramInnerComparison right)
    (target : charts.target ≫ (𝔹).map V.i ≫ right.hom = g.pin.toSplitPinning.inclusion) :
    DiagramAmbientRestriction Q L C₀ where
  x := V.x
  dominant := V.dominant E
  central := V.projected_central
  charts := charts
  left := left
  innerLeft := innerLeft
  source := source
  R := P.D
  i := V.i
  original := V.original
  right := right
  innerRight := innerRight
  target := target


end DiagramOriginalDirection
end Langlands.Endoscopy.Weighted
