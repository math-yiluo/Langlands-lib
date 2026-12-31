import Langlands.Endoscopy.Weighted.PinnedFrameRegular
import Langlands.Endoscopy.Weighted.CommonCoverExponential

/-! # Exponential domain of the common covering vector -/

noncomputable section
open CategoryTheory AlgebraicGeometry Topology
open scoped CategoryTheory.MonObj ValuativeRel
namespace Langlands.Endoscopy.Weighted
open GroupScheme RationalLie GeometricLie
open scoped GroupScheme.Lie.FieldLie RationalLie
set_option maxHeartbeats 3000000
set_option maxRecDepth 6000
set_option synthInstance.maxHeartbeats 230000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace FrameLeviCover
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F]
  {G H : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom] [IsAffineHom H.X.hom]
  {i : H ⟶ G} {B : FrameLeviCover i} {x : Space H} (S : B.Shift x)

private theorem central_bracket {F : Type} [Field F]
    {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
    [LocallyOfFiniteType G.X.hom] {x : Space G}
    (hx : Lie.elementCentralizer G x.toMul = ⊤) (y : Space G) : ⁅x, y⁆ = 0 := by
  let c := Lie.finiteCoordinates G
  have hy : y ∈ Lie.elementCentralizerLie G x.toMul := by
    rw [Lie.elementCentralizerLie_eq_top_of_elementCentralizer_eq_top G x.toMul hx]
    exact Submodule.mem_top
  apply (c.equiv (.of (CommRingCat.of F) F)).injective
  rw [← Lie.adjointDifferentialLieHom_apply_bracket, map_zero]
  exact (Lie.mem_elementCentralizerLie_iff_adjointDifferential_self c x.toMul y.toMul).mp hy

/-- The central summand can be removed before testing power convergence
on the inverse image of the Levi in the derived cover. -/
theorem Shift.topNilpotent (hb : WaldspurgerGroupBound F G)
    (hx : IsTopNilpotent G (Lie.targetMapLinear i F x)) : IsTopNilpotent B.P S.w := by
  have hC := B.cover.isSimplyConnectedCover.isSimplyConnected
  have := hC.isSemisimple.isConnectedReductive.isAffineHom
  have := hC.isSemisimple.isConnectedReductive.smooth
  have := B.red.connectedSpace
  have := B.square.represents.1
  have := B.cover.isConnectedReductive.smooth
  have hc : IsClosedSubgroup B.j := HomImage.isClosedSubgroup_of_mono _
  apply (isTopNilpotent_iff_of_closed _ hc _).mpr
  refine (CoverDifferential.exists_exponential hC hb _
    (DiagramLieCoverLie.targetMapLinear_injective B.cover) ?_ hx).1
  intro z
  rw [← DiagramLeviCoverProof.targetMapLinear_comp, B.square.commutes,
    DiagramLeviCoverProof.targetMapLinear_comp, ← map_sub]
  have he : x - Lie.targetMapLinear B.f F S.w = S.z := by
    exact sub_eq_iff_eq_add.mpr (S.image.symm.trans (add_comm _ _))
  rw [he]
  exact central_bracket S.central z

/-- Topological nilpotence on the common lift yields the domain test
in any identified pinning of the covering Levi. -/
theorem Shift.domain (hb : WaldspurgerGroupBound F G)
    (hx : IsTopNilpotent G (Lie.targetMapLinear i F x))
    {M : DiagramPinned F (SeparableClosure F)} (e : B.P ≅ M.group) (E : DiagramExponential M.group) :
    -(extend (SeparableClosure F) M.group (Lie.targetMapLinear e.hom F S.w)).val ∈ E.domain := by
  have hm := IsConnectedReductive.of_iso e.symm B.red
  have := hm.smooth
  have := hm.connectedSpace
  have hC := B.cover.isSimplyConnectedCover.isSimplyConnected.isSemisimple.isConnectedReductive
  have := hC.isAffineHom
  have := hC.smooth
  have := B.square.represents.1
  have : Mono (e.inv ≫ B.j).hom.hom := by rw [Grp.comp_hom_hom]; infer_instance
  have hc : IsClosedSubgroup (e.inv ≫ B.j) := HomImage.isClosedSubgroup_of_mono _
  have hw := (hb.of_derivedCover B.cover).of_closedSubgroup hc
  have hv := E.mem_of_topNilpotent hm hw ((S.topNilpotent hb hx).map e.hom).neg
  change lieKernelMapLinear M.group (Algebra.ofId F (SeparableClosure F))
    (-(Lie.targetMapLinear e.hom F S.w)) ∈ E.domain at hv
  rw [map_neg] at hv
  exact hv

end FrameLeviCover

namespace Unramified
open GroupScheme GaloisPointComparison CharZeroLocalField LocalGalois LocalGalois.Separable
  Langlands.AlgebraicGeometry.PointTopology
open CentralizerArrangement.CoverCells.Heights.Measures DiagramUnramifiedCharts
attribute [local instance] diagramTopology affineGroup twistedLeviTopology PinnedField.topology
open RationalLie GeometricLie ActionOrbital CentralProjection
open scoped GroupScheme.Lie.FieldLie RationalLie
attribute [local instance] centralizerAction centralizerLieRing centralizerLieAlgebra

universe a b d e w
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F] {D : DiagramReference F}
  {P : InducedRegular.{a,b,d,0,e,0} F}
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
  {Y : Type w} {A : TwistedSpace (rationalPoints G) Y} {U : TwistedUnit A}
  {m : D.G ⟶ G} {V : TwistedUnit P.R.space}
  {T : TwistedLeviModel A U m} {E : TwistChart U V}

namespace PinnedLevi.GeometricTarget.CompactFamily
open Langlands.Geometry.Building TwistedConjugacy DiagramTwistedPointProof
open DiagramFrame.Logarithm.Parameter.Family

variable {J : PinnedLevi T E} {L : PinnedField T} {C : Correction L}
  {W : GeometricTarget J C} {j : P.L.rows.regular} {hp : D.HasPinning}
  {I : DiagramJordan D (W.point (P.L.q j.val))}
  {x : C.O.diagramLocus (W.point (P.L.q j.val))} {Q : DiagramFrame D}
  {K : W.CompactFamily j hp I x Q} {i : {k // K.pairs.survives k}}
  {R : K.Descent i} (H : R.Covers)

namespace Attached
variable {S : Common K.realization i} (U₁ : K.pairs.Restriction i.val S.source)
  {b : Fin (Nat.card {k // K.pairs.survives k})} (N : Attached S (S.z b))

theorem base_nilpotent : IsTopNilpotent N.point.D
    (Lie.targetMapLinear (U₁.f ≫ N.large) F U₁.x) := by
  have hx : LieConjugateOver (SeparableClosure F) U₁.x U₁.x := ⟨1, by rw [map_one]; rfl⟩
  obtain ⟨q, g, hg⟩ := U₁.small.covers U₁.x hx
  change g • U₁.point q = U₁.x at hg
  rw [← hg, target_smul]
  have := N.reductive.smooth
  apply ((exponentialNaturality F N.point.D).2 _ _).1
  exact (isTopNilpotent_iff_of_closed _ N.point.closed_incl _).mpr (N.vector_exp U₁ q).1

variable {G₀ : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G₀.X.hom]
  {f₀ : U₁.H ⟶ G₀} (A₀ : U₁.Refinement f₀)

/-- Identifications of the two Levis with the pinned models, commuting
with the projection of the common cover and the ambient inclusion.
The upper vector is the image of the fixed common lift. -/
structure CoverSquare where
  L₁ : CentralizerLevi N.models.model
  Cv : CentralizerCover L₁
  torus : Cv.TorusModel
  M : DiagramPinned F (SeparableClosure F)
  H₂ : DiagramPinned F (SeparableClosure F)
  [affM : IsAffine M.group.X.left]
  [affH : IsAffine H₂.group.X.left]
  top : A₀.cover.P ≅ M.group
  u : Space M.group
  lift : Lie.targetMapLinear top.hom F A₀.lift.w = u
  shift : ShiftedClass M u
  pinned : LiePinnedCover M H₂
  level : LocalFieldIntegralModel F H₂.group
  action : PinnedCoverAction torus pinned level
  low : shift.n.group ≅ L₁.R
  cover : action.e.hom ≫ Cv.πR = shift.D.f ≫ low.hom
  e : U₁.H ≅ shift.n.group
  base : Lie.targetMapLinear e.hom F U₁.x = shift.basePoint
  square : e.hom ≫ low.hom ≫ L₁.l ≫ L₁.p = U₁.f ≫ N.large
  proj : A₀.cover.f ≫ e.hom = top.hom ≫ shift.D.f

namespace CoverSquare
attribute [instance] affM affH
variable {U₁ N A₀} (B : CoverSquare U₁ N A₀)

def positionChart (hb : WaldspurgerGroupBound F G₀)
    (hx : IsTopNilpotent G₀ (Lie.targetMapLinear f₀ F U₁.x)) : PositionChart U₁ N where
  L₁ := B.L₁
  Cv := B.Cv
  torus := B.torus
  M := B.M
  H := B.H₂
  u := B.u
  shift := B.shift
  pinned := B.pinned
  level := B.level
  action := B.action
  low := B.low
  cover := B.cover
  e := B.e
  base := B.base
  square := B.square
  upper := Classical.choice (diagramGeometricExp B.M.group inferInstance).1
  domain := by
    rw [← B.lift]
    exact A₀.lift.domain hb hx B.top _

end CoverSquare

end Attached

namespace Descent.Covers
local notation "M₁" => R.placement.lower
local notation "N₀" => H.attached i

theorem base_nilpotent : IsTopNilpotent (N₀).point.D
    (Lie.targetMapLinear ((M₁).f ≫ (N₀).large) F (M₁).x) := by
  have h (k : {k // K.pairs.survives k}) (N : Attached R.common k) :
      IsTopNilpotent N.point.D (Lie.targetMapLinear ((M₁).f ≫ N.large) F (M₁).x) := by
    obtain ⟨b, rfl⟩ := R.common.z.surjective k
    exact N.base_nilpotent (M₁)
  exact h i (N₀)

variable (y : Fin (Nat.card {k // K.pairs.survives k}))
local notation "N₁" => H.attached (R.common.z y)

abbrev CoverSquare := Attached.CoverSquare (S := R.common) (b := y) (M₁) (N₁) H.base

namespace CoverSquare
variable {H y} (B : H.CoverSquare y)

/-- Complete the square to a compatible exponential chart. -/
def chart : H.CompatibleChart y where
  C := B.positionChart (N₀).point.bound H.base_nilpotent
  e := B.top
  proj := B.proj
  lift := B.lift

def position := B.chart.position H.base_regular

end CoverSquare
end Descent.Covers
end PinnedLevi.GeometricTarget.CompactFamily
end Unramified
end Langlands.Endoscopy.Weighted
