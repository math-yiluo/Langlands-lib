import Langlands.Endoscopy.Weighted.GeometricLieProof
import Langlands.Endoscopy.StableOrbit.FixedStabilizer
import Langlands.Ngo.LieSectionCoordinates
import Langlands.GroupScheme.Lie.VectorActionProof

/-! # Transporting rational classes to the Lie scheme -/

noncomputable section
open CategoryTheory AlgebraicGeometry MulAction Topology
open Langlands.GroupScheme Langlands.GroupScheme.Lie Langlands.GroupScheme.GaloisCocycle
open Langlands.AlgebraicGeometry.PointTopology Langlands.Ngo
open scoped CategoryTheory.MonObj

namespace Langlands.Endoscopy.Weighted.LieSection
open StableOrbit TwistedConjugacy GeometricLie RationalLie

universe u

/-- The same transporters represent the two sets of rational classes. -/
theorem classes {Γ G X Y : Type*} [Group Γ] [Group G] [MulDistribMulAction Γ G]
    [MulAction Γ X] [MulAction Γ Y] [MulAction G X] [MulAction G Y]
    {x : fixedPoints Γ X} {y : fixedPoints Γ Y} (f : X → Y) (hf : Function.Injective f)
    (hs : ∀ (s : Γ) z, f (s • z) = s • f z) (hg : ∀ (g : G) z, f (g • z) = g • f z)
    (hxy : f x.val = y.val) (A : LieClassPoints G x) :
    ∃ (E : RationalClasses G x ≃ RationalClasses G y) (B : LieClassPoints G y),
      ∀ c, (B.repr (E c)).val = (A.repr c).val := by
  have hfix (g : G) : g • x.val ∈ fixedPoints Γ X ↔ g • y.val ∈ fixedPoints Γ Y := by
    change (∀ s : Γ, s • g • x.val = g • x.val) ↔ ∀ s : Γ, s • g • y.val = g • y.val
    exact forall_congr' fun s => by rw [← hf.eq_iff, hs, hg, hxy]
  let t : Transporter G x → Transporter G y := fun a => ⟨a.val, (hfix _).mp a.property⟩
  have key (a b : Transporter G x) :
      rationalClass G y (t a) = rationalClass G y (t b) ↔ rationalClass G x a = rationalClass G x b := by
    unfold rationalClass
    rw [Quotient.eq, Quotient.eq]
    change (∃ r : fixedGroup Γ G, r.val • b.val • y.val = a.val • y.val) ↔
      ∃ r : fixedGroup Γ G, r.val • b.val • x.val = a.val • x.val
    exact exists_congr fun r => by rw [← hf.eq_iff, hg, hg, hg, hxy]
  let m := fun c => rationalClass G y (t (A.repr c))
  have hi : Function.Injective m := fun c d e =>
    (A.class_repr c).symm.trans (((key _ _).mp e).trans (A.class_repr d))
  have ho : Function.Surjective m := by
    intro d
    let k := classTransporter G y d
    let a : Transporter G x := ⟨k.val, (hfix _).mpr k.property⟩
    exact ⟨rationalClass _ _ a, ((key _ a).mpr (A.class_repr _)).trans (rationalClass_classTransporter d)⟩
  let E := Equiv.ofBijective m ⟨hi, ho⟩
  refine ⟨E, ⟨fun d => t (A.repr (E.symm d)), fun d => E.apply_symm_apply d⟩, ?_⟩
  intro c
  change (A.repr (E.symm (E c))).val = _
  rw [E.symm_apply_apply]

variable {F : Type u} [Field F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] (W : RelativeVector G) (L : Type u) [Field L] [Algebra F L]

local notation "Z" => (cover F L ⟶ W.X)
local notation "B" => (Points L G)

/-- Coordinates over the field extension, using the same chart as `lieSectionEquiv`. -/
def chart (z : Additive (lieKernel G L)) : Z :=
  vectorPoints G L z ≫ ((relativeVectorAffine.2 G).2 W).choose.hom

theorem chart_injective : Function.Injective (chart W L) := by
  intro x y he
  exact (vectorPoints G L).injective ((cancel_mono ((relativeVectorAffine.2 G).2 W).choose.hom).mp he)

local instance : MulAction (L ≃ₐ[F] L) Z := galoisOnSections L W.X
local instance : MulAction B Z := actionOnSections L W.adjointAction

theorem chart_galois (σ : L ≃ₐ[F] L) (z : Additive (lieKernel G L)) :
    chart W L (σ • z) = σ • chart W L z := by
  refine (congrArg (· ≫ ((relativeVectorAffine.2 G).2 W).choose.hom)
    (vectorPoints_naturality G σ.toAlgHom z)).trans ?_
  exact Category.assoc _ _ _

theorem chart_action (g : B) (z : Additive (lieKernel G L)) :
    chart W L (g • z) = g • chart W L z := by
  have he := ((relativeVectorAffine.2 G).2 W).choose_spec.2.2 (adjointAction G)
    (adjointAction_act_vectorPoints G) _ g (vectorPoints G L z)
  rw [adjointAction_act_vectorPoints] at he
  exact he

private theorem section_left {X Y : Over (Spec (CommRingCat.of F))}
    (i : X ≅ Y) (v : cover F F ⟶ X) :
    ((rationalPointEquiv F Y).symm (Iso.homCongr (Iso.refl (cover F F)) i v)).left =
      v.left ≫ i.hom.left := by
  refine (rationalPointEquiv_symm_left F Y _).trans ?_
  rw [Iso.homCongr_apply, Iso.refl_inv, Category.id_comp, Over.comp_left]

private theorem projection_left {X : Over (Spec (CommRingCat.of F))}
    (v : cover F F ⟶ X) :
    ((algSpec (CommRingCat.of F)).map (CommAlgCat.ofHom (Algebra.ofId F L)).op ≫ v).left =
      (sectionProjection L F).left ≫ v.left := rfl

theorem chart_extend (z : Space G) :
    chart W L (extend L G z).val = (fixedSection L (lieSectionEquiv W z)).val := by
  let i := ((relativeVectorAffine.2 G).2 W).choose
  refine (congrArg (· ≫ i.hom) (vectorPoints_naturality G (Algebra.ofId F L) z)).trans ?_
  apply Over.OverMorphism.ext
  have hsec : (lieSectionEquiv W z).left = (vectorPoints G F z).left ≫ i.hom.left :=
    section_left i (vectorPoints G F z)
  change _ = (sectionProjection L F ≫ lieSectionEquiv W z).left
  refine Eq.trans ?_ (congrArg ((sectionProjection L F).left ≫ ·) hsec.symm)
  exact (congrArg (· ≫ i.hom.left) (projection_left L (vectorPoints G F z))).trans
    (Category.assoc _ _ _)

end Langlands.Endoscopy.Weighted.LieSection
