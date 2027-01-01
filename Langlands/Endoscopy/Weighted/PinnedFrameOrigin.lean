import Langlands.Endoscopy.Weighted.PinnedFrameBases
import Langlands.Endoscopy.Weighted.DiagramFiniteShift

/-! # Recovering the reference lift from a finite torus match -/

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

namespace FrameLeviCover.Shift
variable {F : Type} [Field F] [CharZero F] {G H : GroupScheme (Spec (CommRingCat.of F))}
  {i : H ⟶ G} [IsAffineHom G.X.hom] [IsAffineHom H.X.hom]
  {B : FrameLeviCover i} {x : Space H} (S : B.Shift x)

omit [CharZero F] in
private theorem central_mem [LocallyOfFiniteType G.X.hom] {w : Space G}
    (ht : Lie.elementCentralizer G w.toMul = ⊤) :
    w ∈ (LieAlgebra.center F (Space G) : Submodule F (Space G)) := by
  apply (LieModule.mem_maxTrivSubmodule F (Space G) (Space G) _).mpr
  intro y
  let c := Lie.finiteCoordinates G
  have hm : y ∈ Lie.elementCentralizerLie G w.toMul := by
    rw [Lie.elementCentralizerLie_eq_top_of_elementCentralizer_eq_top G w.toMul ht]
    exact Submodule.mem_top
  apply (c.equiv (.of (CommRingCat.of F) F)).injective
  rw [← Lie.adjointDifferentialLieHom_apply_bracket, map_zero]
  exact (Lie.mem_elementCentralizerLie_iff_adjointDifferential c w.toMul y.toMul).mp hm

/-- Uniqueness uses centrality in the ambient group, since the covering
Levi can have a positive-dimensional center of its own. -/
theorem split_unique {z : Space H} {w : Space B.P}
    (hc : Lie.elementCentralizer G (Lie.targetMapLinear i F z).toMul = ⊤)
    (he : Lie.targetMapLinear B.f F w + z = x) :
    z = S.z ∧ w = S.w := by
  have := B.cover.isConnectedReductive.smooth
  have := B.cover.isSimplyConnectedCover.isSimplyConnected.isSemisimple.isConnectedReductive.isAffineHom
  have : Mono i.hom.hom := B.square.mono
  have h := CoverDifferential.complement B.cover.isConnectedReductive B.cover
  have hv : Lie.targetMapLinear B.f F (S.w - w) = z - S.z := by
    rw [map_sub, sub_eq_sub_iff_add_eq_add, S.image, add_comm z, he]
  have hz : z = S.z := by
    apply Lie.targetMapLinear_injective i F
    apply sub_eq_zero.mp
    apply Submodule.disjoint_def.mp h.disjoint
    · refine ⟨Lie.targetMapLinear B.j F (S.w - w), ?_⟩
      rw [← DiagramLeviCoverProof.targetMapLinear_comp, B.square.commutes,
        DiagramLeviCoverProof.targetMapLinear_comp, hv, map_sub]
    · exact Submodule.sub_mem _ (central_mem hc) (central_mem S.central)
  rw [hz] at he
  exact ⟨hz, B.injective F (add_right_cancel (he.trans S.image.symm))⟩

instance : Subsingleton (B.Shift x) where
  allEq S S' := by
    obtain ⟨hz, hw⟩ := S.split_unique S'.central S'.image
    cases S
    cases S'
    cases hz
    cases hw
    rfl

end FrameLeviCover.Shift

namespace DiagramTorusMatch.FiniteShift
variable {F K : Type} [Field F] [Field K] [Algebra F K] [IsAlgClosure F K]
  {m a h b g p n : DiagramPinned F K} {X : DiagramLieData m a h b g}
  {I : DiagramInnerData X p} {D : DiagramShiftData I n}
  {L : Type} [NormedField L] [Algebra F L] [Algebra L K]
  {S : CommGroupScheme (Spec (CommRingCat.of F))} {R : DiagramRootChart I.lattice L S}
  [IsAffineHom S.toGrp.X.hom] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [CharZero F] [CharZero L] [IsUltrametricDist L] [CompleteSpace L] [FiniteDimensional F L]
  {t : DiagramTorusMatch R} {Y : m.lie} (A : t.FiniteShift D Y)

theorem toral_bij : Set.BijOn (D.shift A.Z) (stableToralClass p.pin (I.point t.geometricBarred))
    (stableToralClass n.pin (D.point t.barDerived t.barCenter t.ambientCenter)) := by
  have he := ((diagramInnerClass I).2.2 _ _ _ t.ambient_regular).2.2.2 ⟨A.Ybar, A.source⟩
  rw [← he.2.1]
  exact ((diagramLeviShift D _ _ _ t.ambient_regular A.Zbar A.central
    ⟨A.Ybar, A.source⟩).2.2 A.Z A.transports).2.1

theorem central_iff (Z : n.lie) :
    IsDiagramCentralLie n.pin (D.center.baseChange K t.ambientCenter) Z ↔ Z = A.Z := by
  have h := diagramLeviShift D _ _ _ t.ambient_regular A.Zbar A.central ⟨A.Ybar, A.source⟩
  constructor
  · intro hz
    exact h.2.1.unique (show D.Transports A.Zbar Z from ⟨_, A.central, hz⟩) A.transports
  · rintro rfl
    exact (h.2.2 _ A.transports).1

end DiagramTorusMatch.FiniteShift

private theorem identity_lie {F : Type} [Field F] {G : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom G.X.hom] (x : Space G) : Lie.targetMapLinear (Iso.refl G).hom F x = x := by
  rw [Iso.refl_hom, Lie.targetMapLinear_id, LinearMap.id_apply]

private theorem identity_projection {F : Type} [Field F]
    {G H : GroupScheme (Spec (CommRingCat.of F))} (f : G ⟶ H) :
    f ≫ (Iso.refl H).hom = (Iso.refl G).hom ≫ f := (Category.comp_id f).trans (Category.id_comp f).symm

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
  {R : K.Descent i} {H : R.Covers} (V₀ : H.Bases)

namespace Descent.Covers.Bases
variable {m₀ a₀ h₀ b₀ g₀ : DiagramPinned F (SeparableClosure F)}
  {L₀ : DiagramLieData m₀ a₀ h₀ b₀ g₀}
  {I₀ : DiagramInnerData L₀ V₀.pair.p} {E₀ : I₀.CenterExtension V₀.pair.n V₀.pair.t}
  {N : Type} [NormedField N] [Algebra F N] [Algebra N (SeparableClosure F)]
  [CharZero N] [IsUltrametricDist N] [CompleteSpace N] [FiniteDimensional F N]
  {S₀ : CommGroupScheme (Spec (CommRingCat.of F))} [IsAffineHom S₀.toGrp.X.hom]
  {R₀ : DiagramRootChart I₀.lattice N S₀} {t₀ : DiagramTorusMatch R₀}
  {Y₀ : m₀.lie} (A₀ : t₀.FiniteShift (V₀.pair.shift E₀) Y₀)

/-- Two tests in the actual Levi and its ambient connected centralizer. -/
def Matches : Prop :=
  R.placement.lower.x ∈ stableToralClass V₀.pair.n.pin
    ((V₀.pair.shift E₀).point t₀.barDerived t₀.barCenter t₀.ambientCenter) ∧
  Lie.elementCentralizer (H.attached i).point.D
    (Lie.targetMapLinear (R.placement.lower.f ≫ (H.attached i).large) F A₀.Z).toMul = ⊤

theorem matches_iff : V₀.Matches A₀ ↔
    H.base.lift.w ∈ stableToralClass V₀.pair.p.pin (I₀.point t₀.geometricBarred) ∧
    A₀.Z = H.base.lift.z := by
  constructor
  · rintro ⟨hx, hc⟩
    obtain ⟨w, hw, he⟩ := A₀.toral_bij.surjOn hx
    obtain ⟨hz, hw'⟩ := H.base.lift.split_unique (z := A₀.Z) (w := w) hc he
    exact ⟨hw' ▸ hw, hz⟩
  · rintro ⟨hw, hz⟩
    have he : (V₀.pair.shift E₀).shift A₀.Z H.base.lift.w = R.placement.lower.x := by
      rw [hz]
      exact H.base.lift.image
    exact ⟨he ▸ A₀.toral_bij.mapsTo hw, hz.symm ▸ H.base.lift.central⟩

def pinnedShift (h : V₀.Matches A₀) : Attached.PinnedShift R.placement.lower H.base where
  M := V₀.pair.p
  top := Iso.refl _
  u := H.base.lift.w
  lift := identity_lie _
  shift := A₀.shifted ((V₀.matches_iff A₀).mp h).1
  e := Iso.refl _
  base := (identity_lie _).trans (H.base.lift.image.symm.trans
    (congrArg (Lie.targetMapLinear H.base.cover.f F H.base.lift.w + ·)
      ((V₀.matches_iff A₀).mp h).2.symm))
  proj := identity_projection H.base.cover.f

theorem integral (h : V₀.Matches A₀) : (V₀.pinnedShift A₀ h).Integral := by
  apply (V₀.pinnedShift A₀ h).integral_of_lower V₀.torus
    (CommGroupScheme.groupHom V₀.pair.lower.e.inv)
  exact (Category.comp_id V₀.pair.n.pin.inclusion).trans V₀.pair.lower.inverse

theorem adjoints (h : V₀.Matches A₀) (ext : PinnedLeviExtensionStatement) (hl : H.Levels) :
    Nonempty (H.AdjointFamily (V₀.pinnedShift A₀ h)) :=
  H.exists_adjointFamily _ ext V₀.pair.aligned.upper_chamber (V₀.integral A₀ h) hl

/-- The criterion before any rational representatives of the shifted
class have been chosen. -/
def ToralMatch (E₁ : I₀.CenterExtension V₀.pair.n V₀.pair.t) (t₁ : DiagramTorusMatch R₀) : Prop :=
  R.placement.lower.x ∈ stableToralClass V₀.pair.n.pin
    ((V₀.pair.shift E₁).point t₁.barDerived t₁.barCenter t₁.ambientCenter) ∧
  ∀ Z, IsDiagramCentralLie V₀.pair.n.pin
      ((V₀.pair.shift E₁).center.baseChange (SeparableClosure F) t₁.ambientCenter) Z →
    Lie.elementCentralizer (H.attached i).point.D
      (Lie.targetMapLinear (R.placement.lower.f ≫ (H.attached i).large) F Z).toMul = ⊤

theorem toral_iff : V₀.ToralMatch E₀ t₀ ↔ V₀.Matches A₀ := by
  refine and_congr_right fun _ => ⟨fun h => h _ ((A₀.central_iff A₀.Z).mpr rfl), ?_⟩
  intro hc Z hz
  rw [(A₀.central_iff Z).mp hz]
  exact hc

theorem exists_pinnedShift (hb : IsQuasiSplit b₀.group)
    (hy : Y₀ ∈ stableToralClass m₀.pin t₀.geometricSource) (ht : V₀.ToralMatch E₀ t₀)
    (ext : PinnedLeviExtensionStatement) (hl : H.Levels) :
    ∃ A₁ : t₀.FiniteShift (V₀.pair.shift E₀) Y₀, ∃ h : V₀.Matches A₁,
      Nonempty (H.AdjointFamily (V₀.pinnedShift A₁ h)) := by
  obtain ⟨A₁⟩ := t₀.exists_finiteShift (V₀.pair.shift E₀) Y₀ hb hy
  have h := (V₀.toral_iff A₁).mp ht
  exact ⟨A₁, h, V₀.adjoints A₁ h ext hl⟩

end Descent.Covers.Bases
end PinnedLevi.GeometricTarget.CompactFamily
end Unramified
end Langlands.Endoscopy.Weighted
