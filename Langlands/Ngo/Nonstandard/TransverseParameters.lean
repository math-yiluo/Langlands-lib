import Langlands.Ngo.Nonstandard.DiscriminantOpen
import Mathlib.AlgebraicGeometry.AlgClosed.Basic

/-! # Transverse parameters in affine families -/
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
open Hitchin Hitchin.JetFlat DeltaCodimension FramedSimple

variable {k Ω A B : Type u} [Field k] [Field Ω] [CommRing A] [CommRing B]
  {X : Over (sp k)} {D : LineBundle X.left} {s : sp A ⟶ sp k} {t : sp B ⟶ sp k}
  {I : Type v} [Finite I] {M : Type u} {N : Type z} [AddCommGroup M] [AddCommGroup N]
  {P : RootDatum I M N} {Θ : Type w} [Group Θ] {ρ : EtaleRightTorsor X.left Θ}
  {act : Θ →* P.Aut} {C : ToralTwist X.hom ρ act} {δ : ToralDilation k P} (E : C.Dilation δ)

/-- The framed discriminant for a parameter over any test scheme. -/
def relativeDiscriminant {S : Over (sp k)} (p : Parameter X (E.twistedBase D) S) :
    LineFrameSection D (family X S) (Nat.card I) where
  value f r := C.value ((scalarTwist (.ofGm E.baseAction) D).chart r (f ≫ p))
  natural := by
    intro V W f r g
    rw [Category.assoc, ← LineTwist.chart_natural, ToralTwist.value, ToralTwist.value,
      Over.comp_left, Category.assoc]
    rfl
  change := by
    intro V f r r'
    rw [LineTwist.chart_change]
    have hw := E.weight ((Gm.pointsEquiv X.left V).symm (r.ratio r'))
      ((scalarTwist (.ofGm E.baseAction) D).chart r (f ≫ p))
    rw [MulEquiv.apply_symm_apply] at hw
    exact hw

variable (p : Parameter X (E.twistedBase D) (Over.mk s))

/-- The discriminant is nonzero or has a simple zero along the fibre. -/
def simpleOpen : (family X (Over.mk s)).left.Opens :=
  locus (relativeDiscriminant E p) (projection X _)

private theorem centre_C (Ω : Type u) [Field Ω] :
    sm (PowerSeries.constantCoeff (R := Ω)) ≫ sm PowerSeries.C = 𝟙 (sp Ω) := by
  rw [sm_comp, show (PowerSeries.constantCoeff (R := Ω)).comp PowerSeries.C = RingHom.id Ω from
    RingHom.ext fun _ => PowerSeries.constantCoeff_C _]
  exact Spec.map_id _

/-- Constant-base arcs are preserved and reflected by a base change, even if
it is ramified or nonreduced. -/
theorem relative_hasArc_iff (u : Over.mk t ⟶ Over.mk s)
    (x : sp Ω ⟶ (family X (Over.mk t)).left) :
    HasArc (relativeDiscriminant E ((Over.pullback X.hom).map u ≫ p)) (projection X _) x ↔
    HasArc (relativeDiscriminant E p) (projection X _) (x ≫ ((Over.pullback X.hom).map u).left) := by
  let S := Over.mk s
  let T := Over.mk t
  let q := (Over.pullback X.hom).map u
  have hp := family_isPullback X u
  have hw : q.left ≫ projection X S = projection X T ≫ u.left := hp.w
  have hw' : q.left ≫ (family X S).hom = (family X T).hom := Over.w q
  have hv {V : Over X.left} (j : V ⟶ family X T) (r : LineFrame D V) :
      (relativeDiscriminant E (q ≫ p)).value j r = (relativeDiscriminant E p).value (j ≫ q) r := by
    simp only [relativeDiscriminant, Category.assoc]
  rw [hasArc_iff, hasArc_iff]
  constructor
  · rintro ⟨f, j, r, hx, hj, ha⟩
    refine ⟨f, j ≫ q, r, ?_, ?_, (by rw [← hv]; exact ha)⟩
    · rw [Over.comp_left, ← Category.assoc, hx]
    · change (j ≫ q).left ≫ projection X S = sm PowerSeries.C ≫ (x ≫ q.left) ≫ projection X S
      rw [Over.comp_left, Category.assoc, hw, ← Category.assoc, hj, Category.assoc,
        Category.assoc, Category.assoc, hw]
  · rintro ⟨f, j, r, hx, hj, ha⟩
    let b := sm PowerSeries.C ≫ x ≫ projection X T
    have he : j.left ≫ projection X S = b ≫ u.left := by
      rw [hj, Category.assoc, hw]
      simp only [b, Category.assoc]
    let g := hp.lift j.left b he
    have hg : g ≫ q.left = j.left := hp.lift_fst ..
    have hg' : g ≫ projection X T = b := hp.lift_snd ..
    let l : Over.mk f ⟶ family X T := Over.homMk g (by rw [← hw', ← Category.assoc, hg, Over.w])
    have hl : l ≫ q = j := by ext1; exact hg
    refine ⟨f, l, r, ?_, hg', ?_⟩
    · change sm PowerSeries.constantCoeff ≫ g = x
      apply hp.hom_ext
      · rw [Category.assoc, hg, hx]
      · rw [Category.assoc, hg', show b = sm PowerSeries.C ≫ x ≫ projection X T from rfl,
          ← Category.assoc, centre_C, Category.id_comp]
    · change ((Scheme.ΓSpecIso (.of (PowerSeries Ω))).hom
        ((relativeDiscriminant E (q ≫ p)).value l r)).order < 2
      rwa [hv, hl]

variable [Smooth X.hom]

theorem simpleOpen_pullback (u : Over.mk t ⟶ Over.mk s) :
    simpleOpen E ((Over.pullback X.hom).map u ≫ p) =
      ((Over.pullback X.hom).map u).left ⁻¹ᵁ simpleOpen E p := by
  ext y
  let Y := (family X (Over.mk t)).left
  let x := Y.fromSpecResidueField y
  have hx : x (IsLocalRing.closedPoint (Y.residueField y)) = y :=
    Scheme.fromSpecResidueField_apply y _
  rw [← hx]
  exact (mem_locus _ (projection X (Over.mk t)) x).trans
    ((relative_hasArc_iff E p u x).trans (mem_locus _ (projection X (Over.mk s)) (x ≫ _)).symm)

variable [IsProper X.hom]

/-- No point of the fibre is a multiple zero of the discriminant. -/
def transverseOpen : (sp A).Opens :=
  ⟨(projection X (Over.mk s) '' (simpleOpen E p : Set (family X (Over.mk s)).left)ᶜ)ᶜ,
    ((projection X (Over.mk s)).isClosedMap _ (simpleOpen E p).isOpen.isClosed_compl).isOpen_compl⟩

theorem transverseOpen_pullback (u : Over.mk t ⟶ Over.mk s) :
    transverseOpen E ((Over.pullback X.hom).map u ≫ p) = u.left ⁻¹ᵁ transverseOpen E p := by
  unfold transverseOpen
  simp only [simpleOpen_pullback]
  apply TopologicalSpace.Opens.ext
  exact congrArg (·ᶜ) (Scheme.image_preimage_eq_of_isPullback (family_isPullback X u)
    (simpleOpen E p : Set (family X (Over.mk s)).left)ᶜ)

/-- It suffices to check the points over the given algebraically closed field. -/
theorem mem_transverseOpen [IsAlgClosed Ω] (b : sp Ω ⟶ sp A) :
    b (IsLocalRing.closedPoint Ω) ∈ transverseOpen E p ↔
      ∀ x : sp Ω ⟶ (family X (Over.mk s)).left, x ≫ projection X (Over.mk s) = b →
        x (IsLocalRing.closedPoint Ω) ∈ simpleOpen E p := by
  constructor
  · intro h x hx
    by_contra hn
    exact h ⟨_, hn, congrArg (fun f : sp Ω ⟶ sp A => f (IsLocalRing.closedPoint Ω)) hx⟩
  intro h
  let T := Over.mk (b ≫ s)
  let u : T ⟶ Over.mk s := Over.homMk b rfl
  let q := (Over.pullback X.hom).map u
  let r : (family X T).left ⟶ sp Ω := projection X T
  have hw : q.left ≫ projection X (Over.mk s) = r ≫ b := (family_isPullback X u).w
  change IsLocalRing.closedPoint Ω ∈ u.left ⁻¹ᵁ transverseOpen E p
  rw [← transverseOpen_pullback]
  rintro ⟨y, hy, -⟩
  have : JacobsonSpace (family X T).left := LocallyOfFiniteType.jacobsonSpace r
  obtain ⟨z, hz, hc⟩ := nonempty_inter_closedPoints ⟨y, hy⟩
    (simpleOpen E (q ≫ p)).isOpen.isClosed_compl.isLocallyClosed
  change IsClosed {z} at hc
  have hx := h (pointOfClosedPoint r z hc ≫ q.left) (by
    rw [Category.assoc, hw, ← Category.assoc, pointOfClosedPoint_comp, Category.id_comp])
  rw [Scheme.Hom.comp_apply, pointOfClosedPoint_apply] at hx
  apply hz
  rw [simpleOpen_pullback]
  exact hx

namespace CameralChartData
attribute [local instance] affine finiteI characters cocharacters freeM finiteM freeN finiteN red
  group finiteΘ finiteP etale onto finite_weylGroup

/-- On a represented base this is the simple arc test for the corresponding
section at every geometric point of the curve. -/
theorem mem_transverse_iff (H : CameralChartData.{u,v,w,z} X)
    (e : (schemeYoneda (sp k)).obj (Over.mk s) ≅ base X (H.E.twistedBase D))
    [IsAlgClosed Ω] (b : sp Ω ⟶ sp A) :
    b (IsLocalRing.closedPoint Ω) ∈ transverseOpen H.E (evaluation X e) ↔
      ∀ x : sp Ω ⟶ X.left, x ≫ X.hom = b ≫ s → H.SimpleAt (pointSection e b rfl) x := by
  rw [mem_transverseOpen]
  let S := Over.mk s
  constructor
  · intro h x hx
    let y : sp Ω ⟶ (family X S).left := pullback.lift b x hx.symm
    have hy : y ≫ projection X S = b := pullback.lift_fst _ _ _
    have hy' : y ≫ (family X S).hom = x := pullback.lift_snd _ _ _
    rw [← hy']
    exact (H.mem_simpleLocus e y b hy).mp (h y hy)
  · intro h y hy
    apply (H.mem_simpleLocus e y b hy).mpr
    apply h
    rw [← hy, Category.assoc, Category.assoc]
    exact congrArg (y ≫ ·) (pullback.condition (f := s) (g := X.hom)).symm

end CameralChartData
end Langlands.Ngo.Nonstandard
