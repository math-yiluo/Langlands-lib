import Langlands.Endoscopy.Weighted.PinnedLevelSquare
import Langlands.Endoscopy.Weighted.CommonPosition

/-! # One integral torus for all surviving twists -/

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

namespace Attached
variable {S : Common K.realization i} (U₁ : K.pairs.Restriction i.val S.source)

/-- A torus inside the smaller Levi, maximally split maximal in the
reference centralizer and integral in the original diagram group. -/
structure FrameTorus where
  torus : CommGroupScheme (Spec (CommRingCat.of F))
  t : torus.toGrp ⟶ U₁.H
  maximal : IsMaximallySplitMaximalTorus (t ≫ U₁.f)
  model : LocalFieldIntegralModel F torus.toGrp
  reductive : IsReductive model.group
  integral : model.Hom D.M (t ≫ U₁.f ≫ S.source.twist.i)

namespace FrameTorus
variable {U₁} (B : FrameTorus U₁) (k : {k // K.pairs.survives k})

theorem extends_twist : Nonempty (B.model.Hom (S.model k).target
    (B.t ≫ U₁.f ≫ (S.model k).q.hom)) := by
  obtain ⟨a, ha⟩ := (S.model k).first.2.1
  have : IsClosedImmersion a.hom.hom.hom.left := ha
  obtain ⟨z⟩ := CentralizerModelReduction.exists_hom_of_isClosedImmersion a (B.t ≫ U₁.f)
    (by simpa only [Category.assoc] using B.integral)
  obtain ⟨c⟩ := (S.model k).comparison
  have he : Nonempty (B.model.Hom (S.model k).target ((B.t ≫ U₁.f) ≫ (S.model k).q.hom)) :=
    ⟨z.comp c.toHom⟩
  simpa only [Category.assoc] using he

include B in
/-- Keep the centralizer point, its reductive model and the embedding,
with the transported torus as the distinguished integral torus. -/
theorem positioned (N : Attached S k) : ∃ N' : Attached S k,
    SubgroupFunctor.range N'.models.model.t ≤ SubgroupFunctor.range (U₁.f ≫ N'.large) := by
  let J₀ := S.model k
  let t := B.t ≫ U₁.f ≫ J₀.q.hom
  have ht : IsMaximallySplitMaximalTorus t := by
    simpa only [Category.assoc] using B.maximal.comp_iso J₀.q
  obtain ⟨z⟩ := B.extends_twist k
  obtain ⟨c, hc⟩ := N.models.levi.2.1
  obtain ⟨_, _, ha, hcent⟩ := N.models.centralizer
  have hD : IsConnectedReductive N.point.D :=
    IsConnectedReductive.of_iso N.models.model.model.genericIso.symm
      (N.models.model.reductive.isConnectedReductive_algebraMap F)
  have hJ : IsConnectedReductive J₀.H := IsConnectedReductive.of_iso J₀.q.symm S.source.red
  have hd := isMaximallySplitMaximalTorus_comp_centralizer ha hcent hD hJ ht
  have : IsCommMonObj B.model.group.X := B.model.isCommMonObj_group
  have hz : IsClosedSubgroup z.hom := (IntegralModel.Hom.isClosedSubgroup_isFibrewiseMaximalTorus
    J₀.second.1 ht.1 B.reductive z).1
  let R₀ : CentralizerModel N.point :=
    { torus := B.torus
      t := t ≫ N.models.incl
      maximal := hd
      tM := t ≫ J₀.j
      inLevi := by rw [Category.assoc t, N.models.square, Category.assoc t]
      model := N.models.model.model
      reductive := N.models.model.reductive
      level := N.models.model.level
      torusModel := B.model
      torusReductive := B.reductive
      torusIntegral := z.comp c }
  have hzc := hz.comp hc
  let L₀ : AmbientTwist.Models J₀ N.point :=
    { model := R₀
      incl := N.models.incl
      t := t
      square := N.models.square
      torus := rfl
      inLevi := rfl
      centralizer := N.models.centralizer
      maximal := ht
      ambient := N.models.ambient
      levi := N.models.levi
      torusLevi := ⟨B.reductive, ⟨z, hz⟩, z.integralPoints_eq_comap hz,
        unramifiedUnit_eq_comap _ _ z hz⟩
      torusAmbient := ⟨B.reductive, ⟨z.comp c, hzc⟩, (z.comp c).integralPoints_eq_comap hzc,
        unramifiedUnit_eq_comap _ _ (z.comp c) hzc⟩ }
  let N' : Attached S k := { N with models := L₀ }
  have he : N'.models.model.t = B.t ≫ U₁.f ≫ N'.large := by
    change (B.t ≫ U₁.f ≫ J₀.q.hom) ≫ N.models.incl = _
    simp only [Category.assoc]
    rfl
  refine ⟨N', ?_⟩
  rw [he]
  exact SubgroupFunctor.range_comp_le _ _

end FrameTorus

variable {U₁} {b : Fin (Nat.card {k // K.pairs.survives k})} {N : Attached S (S.z b)}

/-- A single level already supplies a torus over the reference survivor. -/
theorem torus_of_level {B : FrameLeviCover (U₁.f ≫ N.large)} (L₀ : B.Level N.models.model) :
    Nonempty (FrameTorus U₁) := by
  let J₀ := S.model (S.z b)
  obtain ⟨_, _, _, hr⟩ := N.models.centralizer
  have := hr.1
  have he : (L₀.t ≫ U₁.f) ≫ J₀.q.hom = N.models.t := by
    apply Grp.hom_ext
    apply (cancel_mono N.models.incl.hom.hom).mp
    rw [← Grp.comp_hom_hom, ← Grp.comp_hom_hom, N.models.torus]
    simp only [Category.assoc]
    exact congrArg (fun u => u.hom.hom) L₀.torus
  have hi : N.models.t ≫ J₀.q.inv = L₀.t ≫ U₁.f := by
    rw [← he, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  have ht := N.models.maximal.comp_iso J₀.q.symm
  rw [Iso.symm_hom, hi] at ht
  obtain ⟨z, -⟩ := N.models.torusLevi.2.1
  obtain ⟨c⟩ := J₀.comparison
  obtain ⟨a, -⟩ := J₀.first.2.1
  refine ⟨N.models.model.torus, L₀.t, ht, N.models.model.torusModel,
    N.models.model.torusReductive, ?_⟩
  simpa only [Iso.symm_hom, hi, Category.assoc] using ((z.comp c.symm.toHom).comp a)

end Attached

namespace Descent
variable (R : K.Descent i)

/-- All levels use realizations of the same covering Levi and lifted vector. -/
def Covers.Levels {R : K.Descent i} (B : R.Covers) : Prop := ∀ k,
  Nonempty ((B.realization k).cover.Level (B.attached k).models.model)

theorem covers_with_levels (T₀ : Attached.FrameTorus R.placement.lower) :
    ∃ B : R.Covers, B.Levels := by
  choose N hN using fun k => T₀.positioned k (Classical.choice (exists_attached R.common k))
  obtain ⟨B⟩ := R.exists_refinement (N i)
  let C₀ := fun k => Classical.choice (R.common_cover (N i) (N k) B)
  have h (k) : Nonempty (C₀ k).cover.Outer := by
    obtain ⟨_, _, hz, hj⟩ := (N k).large_levi
    exact (C₀ k).cover.exists_outer hz hj
  refine ⟨⟨N, B, C₀, fun k => Classical.choice (h k)⟩, ?_⟩
  intro k
  obtain ⟨b, rfl⟩ := R.common.z.surjective k
  exact ((N _).level_iff R.placement.lower (C₀ _).cover).mpr (hN _)

theorem levels_iff :
    (∃ B : R.Covers, B.Levels) ↔ Nonempty (Attached.FrameTorus R.placement.lower) := by
  constructor
  · rintro ⟨B, h⟩
    obtain ⟨L₀⟩ := h (R.common.z (R.common.z.symm i))
    exact Attached.torus_of_level L₀
  · rintro ⟨T₀⟩
    exact R.covers_with_levels T₀

end Descent
end PinnedLevi.GeometricTarget.CompactFamily
end Unramified
end Langlands.Endoscopy.Weighted
