import Langlands.Endoscopy.Weighted.DiagramFrameReposition
import Langlands.Endoscopy.Weighted.PinnedFrameTorus
import Langlands.GroupScheme.Rational.MaximalSplitTorusConjugacyProof
import Langlands.GroupScheme.Rational.MaximalSplitTorusExtension

/-! # Simultaneous integral levels after a rational change of coordinates -/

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


namespace Descent
variable (R : K.Descent i) (hb : WaldspurgerGroupBound F D.G)
  (g : rationalPoints R.common.source.twist.D)

/-- Keep the smaller Levi in the abstract group and change only the
source embedding and the comparisons that use it. -/
def reposition : K.Descent i := by
  let S := R.common.reposition hb g
  let t : K.parameter.TorusAt S.source S.member :=
    R.place.reposition g (R.common.reposition_member hb g)
  let U₁ := R.placement.lower
  let U₂ : K.pairs.Restriction i.val S.source :=
    { U₁ with
      mem := by
        change _ ∈ K.parameter.orbitAt (R.common.source.reposition g)
        rw [K.parameter.reposition_orbit]
        exact U₁.mem }
  refine ⟨S, R.endoscopic, R.regular, R.direction, t, U₂, R.placement.identifies, ?_⟩
  exact R.placement.image.trans (R.common.reposition_member hb g).symm

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] [CharZero F] in
/-- Conjugate the split direction into a given maximally split maximal
torus, leaving the original split direction in the abstract group. -/
private theorem conjugate {G₁ : GroupScheme (Spec (CommRingCat.of F))}
    (hG : IsConnectedReductive G₁) {A₁ T₁ : CommGroupScheme (Spec (CommRingCat.of F))}
    {a₁ : A₁.toGrp ⟶ G₁} (ha : IsSplitSubtorus a₁)
    {t : T₁.toGrp ⟶ G₁} (ht : IsMaximallySplitMaximalTorus t) :
    ∃ g : rationalPoints G₁, ∃ b : A₁.toGrp ⟶ T₁.toGrp, b ≫ t ≫ (G₁.innerIso g).inv = a₁ := by
  have := hG.isAffineHom
  have := hG.smooth
  obtain ⟨S₁, s₁, h₁, u, hu⟩ := exists_maximalSplitTorus_extension G₁ a₁ ha
  obtain ⟨S₂, s₂, v, h₂, hv⟩ := ht.2
  obtain ⟨g, e₁, he⟩ := (maximalSplitTorusConjugacy F G₁ hG).1 S₁ S₂ s₁ s₂ h₁ h₂
  refine ⟨g, u ≫ e₁.hom ≫ v, ?_⟩
  rw [← cancel_mono (G₁.innerIso g).hom, Category.assoc _ _ (G₁.innerIso g).hom,
    Category.assoc t, Iso.inv_hom_id, Category.comp_id, Category.assoc, Category.assoc, hv,
    ← he, ← Category.assoc, hu]

local notation "H₁" => R.common.source.twist.D
local notation "U₁" => R.placement.lower

/-- A maximally split maximal torus integral in the diagram group, before
requiring any incidence with the smaller Levi. -/
theorem exists_integral : ∃ (T₁ : CommGroupScheme (Spec (CommRingCat.of F)))
    (t : T₁.toGrp ⟶ R.common.source.twist.D), IsMaximallySplitMaximalTorus t ∧
    ∃ Q₁ : LocalFieldIntegralModel F T₁.toGrp, IsReductive Q₁.group ∧
      Nonempty (Q₁.Hom D.M (t ≫ R.common.source.twist.i)) := by
  obtain ⟨N⟩ := exists_attached R.common i
  let J₀ := R.common.model i
  obtain ⟨z, -⟩ := N.models.torusLevi.2.1
  obtain ⟨c⟩ := J₀.comparison
  obtain ⟨a, -⟩ := J₀.first.2.1
  exact ⟨N.models.model.torus, N.models.t ≫ J₀.q.inv, N.models.maximal.comp_iso J₀.q.symm,
    N.models.model.torusModel, N.models.model.torusReductive, ⟨(z.comp c.symm.toHom).comp a⟩⟩

/-- Some rational choice of coordinates puts the integral torus inside
the smaller Levi for this very direction and rational vector. -/
theorem exists_reposition : ∃ g : rationalPoints R.common.source.twist.D,
    Nonempty (Attached.FrameTorus (S := (R.reposition hb g).common)
      (R.reposition hb g).placement.lower) := by
  obtain ⟨T₁, t, ht, Q₁, hQ, ⟨j₁⟩⟩ := R.exists_integral
  obtain ⟨g, b, hg⟩ := conjugate R.common.source.red (U₁).split ht
  let e₁ := (H₁).innerIso g
  obtain ⟨u, hu⟩ := (U₁).centralizer.exists_comp_eq (t ≫ e₁.inv)
    (range_le_torusCentralizer_of_factor _ _ b hg)
  have hm : IsMaximallySplitMaximalTorus (u ≫ (U₁).f) := hu.symm ▸ ht.comp_iso e₁.symm
  refine ⟨g, ⟨T₁, u, hm, Q₁, hQ, ?_⟩⟩
  change Q₁.Hom D.M (u ≫ (U₁).f ≫ e₁.hom ≫ R.common.source.twist.i)
  rw [← Category.assoc, hu, Category.assoc, Iso.inv_hom_id_assoc]
  exact j₁

/-- The same rational change works for every survivor, with the same
choice of covering Levi and lift in their respective realizations. -/
theorem exists_levels : ∃ g : rationalPoints R.common.source.twist.D,
    ∃ B : (R.reposition hb g).Covers, B.Levels := by
  obtain ⟨g, ⟨T₀⟩⟩ := R.exists_reposition hb
  exact ⟨g, (R.reposition hb g).covers_with_levels T₀⟩

end Descent

/-- One descent carrying levels at every survivor. -/
structure LevelDescent (K : W.CompactFamily j hp I x Q) (i : {k // K.pairs.survives k}) where
  descent : K.Descent i
  covers : descent.Covers
  levels : covers.Levels

theorem exists_levelDescent (K : W.CompactFamily j hp I x Q) (i : {k // K.pairs.survives k})
    (hn : D.HasRootNorms) : Nonempty (K.LevelDescent i) := by
  obtain ⟨R⟩ := K.exists_descent i hn
  obtain ⟨g, B, hB⟩ := R.exists_levels (D.bounds_of_norms T hn).1
  exact ⟨_, B, hB⟩

end PinnedLevi.GeometricTarget.CompactFamily
end Unramified
end Langlands.Endoscopy.Weighted
