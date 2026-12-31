import Langlands.Ngo.Nonstandard.FramedSimple
import Langlands.Ngo.Nonstandard.GenericSimple

/-! # Simple discriminant zeros in the universal family -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

universe u v w z
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open Langlands.AlgebraicGeometry.Picard Langlands.AlgebraicGeometry.AlgebraicSpace
open Langlands.GroupScheme
open scoped CategoryTheory.MonObj CategoryTheory.Obj

namespace Langlands.Ngo.Nonstandard
open Hitchin Hitchin.JetFlat DeltaCodimension

variable {A Ω : Type u} [CommRing A] [Field Ω]

namespace FramedSimple

theorem hasArc_iff {Y : Scheme.{u}} {Z : Over Y} {D : LineBundle Y} {n : ℕ}
    (F : LineFrameSection D Z n) (π : Z.left ⟶ sp A) (x : sp Ω ⟶ Z.left) :
    HasArc F π x ↔ ∃ (f : sp (PowerSeries Ω) ⟶ Y) (j : Over.mk f ⟶ Z)
      (r : LineFrame D (Over.mk f)), sm PowerSeries.constantCoeff ≫ j.left = x ∧
      j.left ≫ π = sm PowerSeries.C ≫ x ≫ π ∧
      ((Scheme.ΓSpecIso (.of (PowerSeries Ω))).hom (F.value j r)).order < 2 := by
  constructor
  · rintro ⟨j, r, h, h', ha⟩
    exact ⟨_, chart j, r, h, h', ha⟩
  · rintro ⟨f, ⟨j, _, hj⟩, r, h, h', ha⟩
    change sp (PowerSeries Ω) ⟶ Z.left at j
    change j ≫ Z.hom = f at hj
    subst f
    exact ⟨j, r, h, h', ha⟩

end FramedSimple

namespace CameralChartData
attribute [local instance] affine finiteI characters cocharacters freeM finiteM freeN finiteN red
  group finiteΘ finiteP etale onto finite_weylGroup
variable {k : Type u} [Field k] {X : Over (sp k)} (H : CameralChartData.{u,v,w,z} X)
    {D : LineBundle X.left} {t : sp A ⟶ sp k}
    (e : (schemeYoneda (sp k)).obj (Over.mk t) ≅ base X (H.E.twistedBase D))

/-- The discriminant of the universal parameter, in frames over all test schemes. -/
def discriminantFamily : LineFrameSection D (family X (Over.mk t)) (Nat.card H.I) where
  value f r := H.U.value ((scalarTwist (.ofGm H.E.baseAction) D).chart r (f ≫ evaluation X e))
  natural := by
    intro V W f r g
    rw [Category.assoc, ← LineTwist.chart_natural, ToralTwist.value, ToralTwist.value,
      Over.comp_left, Category.assoc]
    rfl
  change := by
    intro V f r r'
    rw [LineTwist.chart_change]
    have hw := H.E.weight ((Gm.pointsEquiv X.left V).symm (r.ratio r'))
      ((scalarTwist (.ofGm H.E.baseAction) D).chart r (f ≫ evaluation X e))
    rw [MulEquiv.apply_symm_apply] at hw
    exact hw

/-- The open on the product of the curve and the representing affine base
where the discriminant is a unit or has a simple zero along the curve. -/
def simpleLocus : (family X (Over.mk t)).left.Opens :=
  FramedSimple.locus (H.discriminantFamily e) (projection X _)

private theorem restrict_value (b : sp Ω ⟶ sp A) {V : Over X.left}
    (j : V ⟶ family X (Over.mk (b ≫ t))) (r : LineFrame D V) :
    (H.discriminantFamily e).value
      (j ≫ (Over.pullback X.hom).map (Over.homMk b rfl : Over.mk (b ≫ t) ⟶ Over.mk t)) r =
      (discriminantSection H.E (pointSection e b rfl)).value j r := by
  simp only [discriminantFamily, discriminantSection, pointSection, Category.assoc]

theorem mem_simpleLocus [Smooth X.hom] (x : sp Ω ⟶ (family X (Over.mk t)).left)
    (b : sp Ω ⟶ sp A) (hb : x ≫ projection X (Over.mk t) = b) :
    x (IsLocalRing.closedPoint Ω) ∈ H.simpleLocus e ↔
      H.SimpleAt (pointSection e b rfl) (x ≫ (family X (Over.mk t)).hom) := by
  let S := Over.mk t
  let T := Over.mk (b ≫ t)
  let u : T ⟶ S := Over.homMk b rfl
  let q := (Over.pullback X.hom).map u
  have hp := family_isPullback X u
  have hw : q.left ≫ projection X S = projection X T ≫ b := hp.w
  have hw' : q.left ≫ (family X S).hom = (family X T).hom := Over.w q
  rw [simpleLocus, FramedSimple.mem_locus, FramedSimple.hasArc_iff, hb]
  constructor
  · rintro ⟨f, j, r, hx, hj, ha⟩
    let g := hp.lift j.left (sm PowerSeries.C) hj
    have hg : g ≫ q.left = j.left := hp.lift_fst ..
    have hg' : g ≫ projection X T = sm PowerSeries.C := hp.lift_snd ..
    let l : Over.mk f ⟶ family X T := Over.homMk g (by rw [← hw', ← Category.assoc, hg, Over.w])
    have hl : l ≫ q = j := by ext1; exact hg
    refine ⟨f, l, r, hg', ?_, ?_⟩
    · rw [← hx, Category.assoc, Over.w]
      rfl
    · rw [← H.restrict_value e b l r]
      change ((Scheme.ΓSpecIso (.of (PowerSeries Ω))).hom
        ((H.discriminantFamily e).value (l ≫ q) r)).order < 2
      rwa [hl]
  · rintro ⟨f, j, r, hj, hx, ha⟩
    change j.left ≫ projection X T = sm PowerSeries.C at hj
    change x ≫ projection X S = b at hb
    refine ⟨f, j ≫ q, r, ?_, ?_, (by rw [H.restrict_value]; exact ha)⟩
    · apply pullback.hom_ext
      · change _ ≫ projection X S = x ≫ projection X S
        rw [Category.assoc, Over.comp_left, Category.assoc, hw, ← Category.assoc j.left, hj, hb,
          ← Category.assoc, sm_comp]
        have he : (PowerSeries.constantCoeff (R := Ω)).comp PowerSeries.C = RingHom.id Ω :=
          RingHom.ext fun _ => PowerSeries.constantCoeff_C _
        rw [he]
        change Spec.map (𝟙 (.of Ω : CommRingCat)) ≫ b = b
        rw [Spec.map_id, Category.id_comp]
      · change _ ≫ (family X S).hom = x ≫ (family X S).hom
        rw [Category.assoc, Over.w]
        exact hx
    · rw [Over.comp_left, Category.assoc, hw, ← Category.assoc, hj]

end CameralChartData
end Langlands.Ngo.Nonstandard
