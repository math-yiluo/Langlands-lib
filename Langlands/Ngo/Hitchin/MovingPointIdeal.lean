import Langlands.Ngo.Hitchin.LineDegreeDescent
import WeilConjectures.AlgebraicGeometry.RelativeEffectiveCartier

/-! # Moving point ideals along a smooth open curve -/

noncomputable section
universe u
open CategoryTheory Limits AlgebraicGeometry TopologicalSpace
open Langlands.AlgebraicGeometry.Picard
open scoped AlgebraicGeometry.Scheme.Modules

namespace Langlands.Ngo.Hitchin.Multidegree

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxHeartbeats 120000
set_option maxHeartbeats 800000

open Scheme.IdealSheafData

lemma ker_comap {A B C D : Scheme.{u}} {i : A ⟶ B} {f : A ⟶ C} {g : B ⟶ D}
    {j : C ⟶ D} [IsClosedImmersion g] (sq : IsPullback i f g j) :
    g.ker.comap j = f.ker := by
  rw [← ker_fst_of_isClosedImmersion, ← sq.flip.isoPullback_hom_fst, Scheme.Hom.ker_comp_of_isIso]

private lemma invertible_near_support {X V : Scheme.{u}} (j : V ⟶ X) [IsOpenImmersion j]
    {J : X.IdealSheafData} (hs : (J.support : Set X) ⊆ Set.range j)
    (h : (J.comap j).IsInvertible) : J.IsInvertible := by
  let U : X.Opens := ⟨(J.support : Set X)ᶜ, J.support.isClosed.isOpen_compl⟩
  have ht : J.comap U.ι = ⊤ := by
    apply (support_eq_bot_iff _).mp
    rw [support_comap]
    ext z
    exact iff_false_intro z.property
  let Z : Bool → Scheme.{u} := fun b => cond b V U.toScheme
  let g : ∀ b, Z b ⟶ X := fun b => by cases b; exact U.ι; exact j
  have : ∀ b, IsOpenImmersion (g b) := by
    intro b
    cases b
    · exact inferInstanceAs (IsOpenImmersion U.ι)
    · exact inferInstanceAs (IsOpenImmersion j)
  refine IsInvertible.of_iSup_opensRange_eq_top g (eq_top_iff.mpr fun x _ => Opens.mem_iSup.mpr ?_) ?_
  · by_cases hx : x ∈ J.support
    · exact ⟨true, hs hx⟩
    · exact ⟨false, ⟨⟨x, hx⟩, rfl⟩⟩
  · intro b
    cases b
    · change (J.comap U.ι).IsInvertible
      rw [ht]
      exact isInvertible_top
    · exact h

/-- A section in a relatively smooth open curve has invertible ideal in the ambient space. -/
lemma sectionIdeal {T X V : Scheme.{u}} (p : X ⟶ T) [IsSeparated p] (j : V ⟶ X)
    [IsOpenImmersion j] (q : V ⟶ T) [SmoothOfRelativeDimension 1 q] (s : T ⟶ X)
    (hs : s ≫ p = 𝟙 _) (t : T ⟶ V) (ht : t ≫ q = 𝟙 _) (he : t ≫ j = s) : s.ker.IsInvertible := by
  have : IsClosedImmersion (s ≫ p) := by rw [hs]; infer_instance
  have := IsClosedImmersion.of_comp s p
  have : IsClosedImmersion (t ≫ j) := by rw [he]; infer_instance
  have := IsClosedImmersion.of_comp t j
  refine invertible_near_support j ?_ ?_
  · rw [Scheme.Hom.support_ker, s.isClosedEmbedding.isClosed_range.closure_eq]
    rintro _ ⟨x, rfl⟩
    exact ⟨t x, by rw [← he]; rfl⟩
  · have sq : IsPullback (𝟙 _) t s j := IsPullback.of_horiz_isIso_mono ⟨by simp [he]⟩
    rw [ker_comap sq]
    have := IsClosedImmersion.isIso_lift t.ker.subschemeι t (ker_subschemeι _)
    let e := asIso (IsClosedImmersion.lift t.ker.subschemeι t (ker_subschemeι t.ker).le)
    have ef : e.hom ≫ t.ker.subschemeι = t := IsClosedImmersion.lift_fac _ _ _
    have eq : t.ker.subschemeι ≫ q = e.inv := by
      rw [← cancel_epi e.hom, ← Category.assoc, ef, e.hom_inv_id, ht]
    have : IsIso (t.ker.subschemeι ≫ q) := by rw [eq]; infer_instance
    exact isInvertible_of_isFinite_of_flat q inferInstance inferInstance inferInstance

variable {k : Type u} [Field k] (Y V : Over (Spec (.of k)))
local notation "pt" => Over.mk (𝟙 (Spec (CommRingCat.of k)))
local notation "Pic" => Langlands.AlgebraicGeometry.Picard.Group
variable (j : V.left ⟶ Y.left) [IsOpenImmersion j] (hj : j ≫ Y.hom = V.hom)
  [IsSeparated Y.hom] [SmoothOfRelativeDimension 1 V.hom]

include hj in
lemma pointInvertible (s : pt ⟶ V) : (s.left ≫ j).ker.IsInvertible :=
  sectionIdeal Y.hom j V.hom _ (by rw [Category.assoc, hj, Over.w]; rfl) s.left (Over.w s) rfl

/-- The class of the graph ideal on the product with the parameter first. -/
def graphClass : Pic (family Y V).left := by
  let g : V.left ⟶ pullback V.hom Y.hom := pullback.lift (𝟙 _) j (by simpa using hj.symm)
  let a := pullback.map V.hom V.hom V.hom Y.hom (𝟙 _) j (𝟙 _) (by simp) (by simp [hj])
  let d : V.left ⟶ pullback V.hom V.hom := pullback.lift (𝟙 _) (𝟙 _) rfl
  exact idealClass (sectionIdeal (pullback.fst V.hom Y.hom) a (pullback.fst V.hom V.hom)
    g (pullback.lift_fst _ _ _) d (pullback.lift_fst _ _ _) (by
      apply pullback.hom_ext <;> simp [a, d, g]))

lemma graphClass_fiber (s : pt ⟶ V) :
    Group.pullback (parameterFiber Y s).left (graphClass Y V j hj) =
      idealClass (pointInvertible Y V j hj s) := by
  let g : V.left ⟶ pullback V.hom Y.hom := pullback.lift (𝟙 _) j (by simpa using hj.symm)
  have : IsClosedImmersion (g ≫ pullback.fst V.hom Y.hom) := by
    rw [pullback.lift_fst]; infer_instance
  have := IsClosedImmersion.of_comp g (pullback.fst V.hom Y.hom)
  have sq : IsPullback s.left (s.left ≫ j) g (parameterFiber Y s).left := by
    refine IsPullback.of_bot ?_ ?_ (parameterSquare Y s)
    · rw [Category.assoc, hj, Over.w, show g ≫ pullback.fst V.hom Y.hom = 𝟙 _ from pullback.lift_fst _ _ _]
      change IsPullback s.left (𝟙 (Spec (.of k))) (𝟙 V.left) s.left
      exact IsPullback.of_id_snd (f := s.left)
    · apply pullback.hom_ext <;> simp [g, parameterFiber]
      rw [← Category.assoc j, hj, ← Category.assoc, Over.w]
      exact (Category.id_comp _).symm
  have hi : (g.ker.comap (parameterFiber Y s).left).IsInvertible := by
    rw [ker_comap sq]
    exact pointInvertible Y V j hj s
  unfold graphClass
  exact (idealClass_pullback _ _ hi).trans (idealClass_congr _ _ (ker_comap sq))

lemma pointClass_eq [ConnectedSpace V.left] (s t : pt ⟶ V) :
    lineClass Y (idealClass (pointInvertible Y V j hj s)) =
      lineClass Y (idealClass (pointInvertible Y V j hj t)) := by
  rw [← graphClass_fiber Y V j hj s, ← graphClass_fiber Y V j hj t]
  exact lineClass_family Y s t _

end Langlands.Ngo.Hitchin.Multidegree
