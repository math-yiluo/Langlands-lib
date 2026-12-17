import Langlands.Ngo.CameralTwistedRoot
import Langlands.Ngo.CameralRootFrame
import Langlands.Ngo.CameralRootDescent
import Langlands.GroupScheme.RepresentabilityTransfer
import Langlands.GroupScheme.CommutativeSubquotients

/-! # The subgroup associated to the geometric root locus -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory AlgebraicGeometry Opposite
open Langlands.GroupScheme
open scoped CategoryTheory.MonObj
universe u v w z

namespace Langlands.Ngo.Cameral.RootDescent

variable {k : Type u} [Field k] {I : Type w} [Finite I] {X : Type u} {Y : Type z}
  [AddCommGroup X] [AddCommGroup Y] {P : RootDatum I X Y}
  {S : Scheme.{u}} {f : S ⟶ Spec (CommRingCat.of k)}
  {D E : Type v} [Group D] [Group E] {ρ : EtaleRightTorsor S D} {Q : EtaleRightTorsor S E}
  {a : D →* P.Aut} {θ : E →* D} {A : ToralTwist f ρ a}
  {T : Over S} {c : T ⟶ A.base.bundle} (F : TwistedFixed A)

/-- Test the fixed group element itself at all reflection-fixed lifts in outer frames. -/
def GoodAt (L : Type u) [Field L] (x : Spec (.of L) ⟶ F.group.X.left) : Prop :=
  ∀ (r : Spec (.of L) ⟶ S) (b : Over.mk r ⟶ A.base.bundle)
    (y : Over.mk b.left ⟶ F.group.X), y.left = x → ∀ (p : Frame A (.id ρ) b) (i : I),
      p.weyl (RootPairing.weylGroup.ofIdx P i) = p →
      F.evaluation.eval p y (.ofAdd (P.root i)) = 1

lemma goodAt_iff {L : Type u} [Field L] {r : Spec (.of L) ⟶ S} {b : Over.mk r ⟶ A.base.bundle}
    (y : Over.mk b.left ⟶ F.group.X) :
    GoodAt F L y.left ↔ ∀ (p : Frame A (.id ρ) b) (i : I),
      p.weyl (RootPairing.weylGroup.ofIdx P i) = p →
      F.evaluation.eval p y (.ofAdd (P.root i)) = 1 := by
  refine ⟨fun h => h r b y rfl, ?_⟩
  intro h r' b' y' hy'
  have hb : b'.left = b.left := (Over.w y').symm.trans ((congrArg (· ≫ F.group.X.hom) hy').trans
    (Over.w y))
  have hr : r' = r := (Over.w b').symm.trans ((congrArg (· ≫ A.base.bundle.hom) hb).trans
    (Over.w b))
  subst r'
  obtain rfl : b' = b := by ext1; exact hb
  obtain rfl : y' = y := by ext1; exact hy'
  exact h

/-- Require the geometric test also after changing the algebraically closed field. -/
def Good (L : Type u) [Field L] (x : Spec (.of L) ⟶ F.group.X.left) : Prop :=
  ∀ (K : Type u) [Field K] [IsAlgClosed K] (t : Spec (.of K) ⟶ Spec (.of L)),
    GoodAt F K (t ≫ x)

lemma mem_iff_at (δ : Q.ChangeOfGroup ρ θ) (c : T ⟶ A.base.bundle)
    (x : Over.mk c.left ⟶ F.group.X) :
    F.evaluation.inFrames δ c x ∈ rootFamilies A δ c ↔
    ∀ (L : Type u) [Field L] [IsAlgClosed L] (t : Spec (.of L) ⟶ T.left),
      GoodAt F L (t ≫ x.left) := by
  rw [Evaluation.inFrames, MonoidHom.comp_apply, reframe_mem_iff]
  constructor
  · intro h L _ _ t
    let g : Over.mk (t ≫ T.hom) ⟶ T := Over.homMk t
    exact (goodAt_iff F (b := g ≫ c) (overParameter g rfl ≫ x)).mpr (h L _ g)
  · intro h L _ _ r g
    exact (goodAt_iff F (b := g ≫ c) (overParameter g rfl ≫ x)).mp (h L g.left)

/-- The all-test criterion reduces to the geometric points of the fixed group. -/
lemma mem_iff (δ : Q.ChangeOfGroup ρ θ) (c : T ⟶ A.base.bundle)
    (x : Over.mk c.left ⟶ F.group.X) :
    F.evaluation.inFrames δ c x ∈ rootFamilies A δ c ↔
    ∀ (L : Type u) [Field L] [IsAlgClosed L] (t : Spec (.of L) ⟶ T.left),
      Good F L (t ≫ x.left) := by
  rw [mem_iff_at]
  constructor
  · intro h L _ _ t K _ _ p
    rw [← Category.assoc]
    exact h K (p ≫ t)
  · intro h L _ _ t
    simpa only [Category.id_comp] using h L t L (𝟙 _)

variable (U : F.group.X.left.Opens)
  (hu : ∀ (L : Type u) [Field L] [IsAlgClosed L] (p : Spec (.of L) ⟶ F.group.X.left),
    Good F L p ↔ p (IsLocalRing.closedPoint L) ∈ U)

include hu in
lemma mem_iff_range (δ : Q.ChangeOfGroup ρ θ) (c : T ⟶ A.base.bundle)
    (x : Over.mk c.left ⟶ F.group.X) :
    F.evaluation.inFrames δ c x ∈ rootFamilies A δ c ↔ Set.range x.left ⊆ U := by
  rw [mem_iff]
  constructor
  · rintro h _ ⟨z, rfl⟩
    obtain ⟨L, _, _, t, rfl⟩ := geometric_point z
    exact (hu L _).mp (h L t)
  · intro h L _ _ t
    exact (hu L _).mpr (h ⟨_, rfl⟩)

/-- A relative test of the fixed group viewed as a parameter over the original scheme. -/
def parameter (Z : Over A.base.bundle.left) :
    Over.mk (Z.hom ≫ A.base.bundle.hom) ⟶ A.base.bundle := Over.homMk Z.hom

/-- Restricting the fixed group to the geometric root locus is a subgroup functor. -/
def points (h : ∀ (L : Type u) [Field L] [IsAlgClosed L] (p : Spec (.of L) ⟶ F.group.X.left),
    Good F L p ↔ p (IsLocalRing.closedPoint L) ∈ U) : SubgroupFunctor F.group.toGrp where
  carrier Z := (rootFamilies A (.id ρ) (parameter Z)).comap
    (F.evaluation.inFrames (.id ρ) (parameter Z))
  comp_mem {Z W} g x hx := by
    refine (mem_iff_range F U h (.id ρ) (parameter W) (g ≫ x)).mpr ?_
    have hs := (mem_iff_range F U h (.id ρ) (parameter Z) x).mp hx
    rintro _ ⟨w, rfl⟩
    exact hs ⟨g.left w, rfl⟩

set_option maxHeartbeats 800000

private theorem of_mono (J : GroupScheme A.base.bundle.left) (j : J ⟶ F.group.toGrp)
    (ha : IsAffineHom J.X.hom) (ho : IsOpenImmersion j.hom.hom.left)
    (h : ∀ (W : Over A.base.bundle.left) (x : W ⟶ F.group.X),
      x ∈ (points F U hu).carrier W ↔ ∃ z, z ≫ j.hom.hom = x) : Nonempty (TwistedRoot F) := by
  have := isCommMonObj_of_mono j
  refine ⟨⟨{ toGrp := J }, j, ha, ho, ?_⟩⟩
  intro E _ Q θ δ T c
  constructor
  · intro x y hxy
    rw [Evaluation.inFrames_precomp, Evaluation.inFrames_precomp] at hxy
    exact (cancel_mono j.hom.hom).mp ((F.fixed δ c).injective hxy)
  · apply Subgroup.ext
    intro y
    obtain ⟨x, rfl⟩ := (F.fixed δ c).surjective y
    refine Iff.trans ?_ ((mem_iff_range F U hu δ c x).symm)
    refine Iff.trans ?_ ((mem_iff_range F U hu (.id ρ) (parameter (Over.mk c.left)) x))
    refine Iff.trans ?_ (h _ x).symm
    constructor
    · rintro ⟨z, hz⟩
      rw [Evaluation.inFrames_precomp] at hz
      exact ⟨z, (F.fixed δ c).injective hz⟩
    · rintro ⟨z, hz⟩
      exact ⟨z, by rw [Evaluation.inFrames_precomp, hz]⟩

include hu in
/-- The represented subgroup carries the required evaluation in every auxiliary frame. -/
theorem subgroup (ha : IsAffineHom U.ι) : Nonempty (TwistedRoot F) := by
  let Z := Over.mk (U.ι ≫ F.group.X.hom)
  let i : Z ⟶ F.group.X := Over.homMk U.ι
  have : IsOpenImmersion i.left := inferInstanceAs (IsOpenImmersion U.ι)
  have : Mono i := by infer_instance
  let B := points F U hu
  have hi (W : Over A.base.bundle.left) (x : W ⟶ F.group.X) :
      x ∈ B.carrier W ↔ ∃ y : W ⟶ Z, y ≫ i = x := by
    refine (mem_iff_range F U hu (.id ρ) (parameter W) x).trans ?_
    rw [← U.range_ι]
    constructor
    · intro hx
      let y := IsOpenImmersion.lift U.ι x.left hx
      have hy : y ≫ U.ι = x.left := IsOpenImmersion.lift_fac _ _ _
      exact ⟨Over.homMk y (by change y ≫ U.ι ≫ _ = _; rw [← Category.assoc, hy, Over.w]),
        by ext1; exact hy⟩
    · rintro ⟨y, rfl⟩ _ ⟨w, rfl⟩
      exact ⟨y.left w, rfl⟩
  have : IsAffineHom F.group.X.hom := F.affine
  refine of_mono F U hu _ (B.representingHom i hi)
    (inferInstanceAs (IsAffineHom (U.ι ≫ F.group.X.hom))) ?_ ?_
  · rw [B.representingHom_hom]
    exact ‹IsOpenImmersion i.left›
  · rw [B.representingHom_hom]
    exact hi

end Langlands.Ngo.Cameral.RootDescent
