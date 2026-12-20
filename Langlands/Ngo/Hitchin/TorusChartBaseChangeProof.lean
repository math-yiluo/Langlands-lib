import Langlands.Ngo.Hitchin.TorusChartBaseChange
import Langlands.GroupScheme.Lie.RelativeVectorBaseChangeProof

/-! # Base change of the toral cover, its action and the regular torus chart

This module proves `Langlands.Ngo.Hitchin.TorusChartBaseChangeStatement`.
-/

noncomputable section
set_option autoImplicit false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open Langlands.GroupScheme
open scoped CategoryTheory.MonObj CategoryTheory.Obj

universe u v w z

namespace Langlands.Ngo.Hitchin

namespace TorusChartBaseChangeProof

/-- Étaleness over an open of the target passes along any cartesian square to the
preimage of that open. -/
theorem etale_restrict_of_isPullback {P T C Y : Scheme.{u}} {f : P ⟶ T} {p : P ⟶ Y}
    {π : T ⟶ C} {a : Y ⟶ C} (h : IsPullback f p π a) (rs : C.Opens) [Etale (π ∣_ rs)] :
    Etale (p ∣_ (a ⁻¹ᵁ rs)) := by
  set U := a ⁻¹ᵁ rs
  have h1 := isPullback_morphismRestrict π rs
  have hw : (p ∣_ U ≫ a ∣_ rs) ≫ rs.ι = ((p ⁻¹ᵁ U).ι ≫ f) ≫ π := by
    rw [Category.assoc, morphismRestrict_ι, morphismRestrict_ι_assoc, Category.assoc, h.w]
  let k := h1.lift (p ∣_ U ≫ a ∣_ rs) ((p ⁻¹ᵁ U).ι ≫ f) hw
  have outer : IsPullback ((p ⁻¹ᵁ U).ι ≫ f) (p ∣_ U) π (U.ι ≫ a) :=
    (isPullback_morphismRestrict p U).flip.paste_horiz h
  have hk : IsPullback (p ∣_ U) k (a ∣_ rs) (π ∣_ rs) := by
    refine (IsPullback.of_right ?_ (h1.lift_fst _ _ _) h1.flip).flip
    rw [h1.lift_snd, morphismRestrict_ι]
    exact outer
  exact MorphismProperty.of_isPullback hk.flip ‹_›

variable {S S' : Scheme.{u}} (q : S' ⟶ S)

/-- The pullback of a morphism over `S` along `q : S' ⟶ S` is its base change along the
first projection of the target. -/
theorem isPullback_pullback_map {T C : Over S} (π : T ⟶ C) :
    IsPullback (pullback.fst T.hom q) ((Over.pullback q).map π).left π.left
      (pullback.fst C.hom q) := by
  refine (IsPullback.of_right (h₁₂ := pullback.snd C.hom q) (h₂₂ := C.hom) (v₁₃ := q) ?_ ?_
    (IsPullback.of_hasPullback C.hom q).flip).flip
  · have e1 : ((Over.pullback q).map π).left ≫ pullback.snd C.hom q = pullback.snd T.hom q := by
      simp
    have e2 : π.left ≫ C.hom = T.hom := Over.w π
    rw [e1, e2]
    exact (IsPullback.of_hasPullback T.hom q).flip
  · simp

variable {G : GroupScheme S} {T C : Over S}

/-- Invariance of a morphism under an action survives pullback of the action. -/
theorem pullAction_isInvariant {α : SchemeAction G T} {π : T ⟶ C} (hπ : α.IsInvariant π) :
    (Lie.pullAction q α).IsInvariant ((Over.pullback q).map π) := by
  intro R w t
  let A := Over.mapPullbackAdj q
  apply (A.homEquiv R C).symm.injective
  rw [A.homEquiv_naturality_right_symm, A.homEquiv_naturality_right_symm, Lie.pullAction_apply,
    hπ]

end TorusChartBaseChangeProof

open TorusChartBaseChangeProof

variable {B B' : Scheme.{u}} {X : Over B} {X' : Over B'} (q : X'.left ⟶ X.left)
  {C T P : Over X.left} {rs : C.left.Opens} {π : T ⟶ C}

namespace TorusChartBaseChangeProof

/-- Simple transitivity on regular lifts survives pullback of the action. -/
theorem simplyTransitiveOver_pullAction {L : GroupScheme X.left} {α : SchemeAction L T}
    (hst : SimplyTransitiveOver X rs π α) :
    SimplyTransitiveOver X' (pullback.fst C.hom q ⁻¹ᵁ rs) ((Over.pullback q).map π)
      (Lie.pullAction q α) := by
  intro R t t' ht hr
  let A := Over.mapPullbackAdj q
  have h1 : (A.homEquiv R T).symm t ≫ π = (A.homEquiv R T).symm t' ≫ π := by
    rw [← A.homEquiv_naturality_right_symm, ← A.homEquiv_naturality_right_symm, ht]
  have h2 : Set.range (((A.homEquiv R T).symm t).left ≫ π.left) ⊆ (rs : Set C.left) := by
    have e : ((A.homEquiv R T).symm t).left ≫ π.left =
        (t.left ≫ ((Over.pullback q).map π).left) ≫ pullback.fst C.hom q := by
      change (t.left ≫ pullback.fst T.hom q) ≫ π.left = _
      simp
    rw [e]
    rintro _ ⟨x, rfl⟩
    rw [Scheme.Hom.comp_apply]
    exact hr ⟨x, rfl⟩
  obtain ⟨w, hw, hu⟩ := hst ((Over.map q).obj R) _ _ h1 h2
  refine ⟨(baseChangePointsEquiv q L R).symm w, ?_, ?_⟩
  · apply (A.homEquiv R T).symm.injective
    rw [Lie.pullAction_apply, MulEquiv.apply_symm_apply, hw]
  · intro w' hw'
    apply (baseChangePointsEquiv q L R).injective
    rw [MulEquiv.apply_symm_apply]
    apply hu
    rw [← Lie.pullAction_apply, hw']

variable {V : Over ((Over.pullback q).obj C).left}

/-- A test scheme over `C ×_X X'` regarded over `X` in the two possible ways: through
`C`, and through `X'`. The morphism is the identity of the underlying scheme. -/
def compare (V : Over ((Over.pullback q).obj C).left) :
    (Over.map C.hom).obj ((Over.map (pullback.fst C.hom q)).obj V) ⟶
      (Over.map q).obj ((Over.map ((Over.pullback q).obj C).hom).obj V) :=
  Over.homMk (𝟙 V.left) (by simp [pullback.condition])

/-- A regular torus frame is determined by its toral lift and its outer frame. -/
theorem frame_ext {U : Over C.left} (F G : RegularTorusFrame rs π P U)
    (hb : F.b = G.b) (hw : F.w = G.w) : F = G := by
  cases F
  cases G
  congr

section Frames

variable {Θ : Type v} [Group Θ] {L : GroupScheme X.left} {W : Type w} [Group W]
  {φ : Θ →* MulAut W}
  (F : RegularTorusFrame (pullback.fst C.hom q ⁻¹ᵁ rs) ((Over.pullback q).map π)
    ((Over.pullback q).obj P) V)
  (Z : DeckSections P L φ) (α : SchemeAction L T) (hπ : α.IsInvariant π)
  (hπ' : (Lie.pullAction q α).IsInvariant ((Over.pullback q).map π))
  (g : SemidirectProduct W Θ φ)

/-- The adjoint of the outer frame is the projected outer frame. -/
theorem compare_outerPoint :
    compare q V ≫ ((Over.mapPullbackAdj q).homEquiv _ P).symm F.outerPoint =
      (F.project q).outerPoint :=
  Over.OverMorphism.ext (Category.id_comp _)

/-- The adjoint of the toral lift is the projected toral lift. -/
theorem compare_toralPoint :
    compare q V ≫ ((Over.mapPullbackAdj q).homEquiv _ T).symm F.toralPoint =
      (F.project q).toralPoint :=
  Over.OverMorphism.ext (Category.id_comp _)

/-- The toral lifts agree: by `Lie.pullAction_apply` the pulled back action is the
original action on adjoint points. -/
theorem project_move_b : ((F.move (Z.pullback q) (Lie.pullAction q α) hπ' g).project q).b =
    ((F.project q).move Z α hπ g).b := by
  have h1 : ((F.move (Z.pullback q) (Lie.pullAction q α) hπ' g).project q).b =
      (((Over.mapPullbackAdj q).homEquiv _ T).symm ((Lie.pullAction q α).act
        (F.outerPoint ≫ (Over.pullback q).map (Z.coord g.left⁻¹)) F.toralPoint)).left := rfl
  have hc : baseChangePointsEquiv q L _
      (F.outerPoint ≫ (Over.pullback q).map (Z.coord g.left⁻¹)) =
      ((Over.mapPullbackAdj q).homEquiv _ P).symm F.outerPoint ≫ Z.coord g.left⁻¹ :=
    (Over.mapPullbackAdj q).homEquiv_naturality_right_symm _ _
  have key := α.naturality (compare q V)
    (((Over.mapPullbackAdj q).homEquiv _ P).symm F.outerPoint ≫ Z.coord g.left⁻¹)
    (((Over.mapPullbackAdj q).homEquiv _ T).symm F.toralPoint)
  rw [← Category.assoc, compare_outerPoint, compare_toralPoint] at key
  rw [h1, Lie.pullAction_apply, hc]
  exact (Category.id_comp _).symm.trans (congrArg (fun f => f.left) key)

/-- The outer frames agree, by naturality of the pullback adjunction. -/
theorem project_move_w : ((F.move (Z.pullback q) (Lie.pullAction q α) hπ' g).project q).w =
    ((F.project q).move Z α hπ g).w := by
  have h1 : ((F.move (Z.pullback q) (Lie.pullAction q α) hπ' g).project q).w =
      (((Over.mapPullbackAdj q).homEquiv _ P).symm
        (F.outerPoint ≫ (Over.pullback q).map (Z.deck g.right⁻¹).asIso.hom)).left := rfl
  have key : compare q V ≫ (((Over.mapPullbackAdj q).homEquiv _ P).symm F.outerPoint ≫
      (Z.deck g.right⁻¹).asIso.hom) = (F.project q).outerPoint ≫ (Z.deck g.right⁻¹).asIso.hom := by
    rw [← Category.assoc, compare_outerPoint]
  rw [h1, (Over.mapPullbackAdj q).homEquiv_naturality_right_symm]
  exact (Category.id_comp _).symm.trans (congrArg (fun f => f.left) key)

/-- Projecting a translated frame to the original curve is the same as translating
the projected frame. -/
theorem project_move : (F.move (Z.pullback q) (Lie.pullAction q α) hπ' g).project q =
    (F.project q).move Z α hπ g :=
  frame_ext _ _ (project_move_b q F Z α hπ hπ' g) (project_move_w q F Z α hπ hπ' g)

end Frames

end TorusChartBaseChangeProof

open TorusChartBaseChangeProof

/-- Ngô §§5.3–5.5: the toral cover, its invariant simply transitive action and every
regular torus chart respecting the deck sections pass to an arbitrary change of curve. -/
theorem torusChartBaseChange : TorusChartBaseChangeStatement.{u, v, w, z} := by
  intro B B' X X' q C T rs π _ _ _ _ L α hπ hst rs' π' α'
  have sq := isPullback_pullback_map q π
  have hπ' : α'.IsInvariant π' := pullAction_isInvariant q hπ
  refine ⟨MorphismProperty.of_isPullback sq ‹_›, MorphismProperty.of_isPullback sq ‹_›,
    MorphismProperty.of_isPullback sq ‹_›, etale_restrict_of_isPullback sq rs,
    simplyTransitiveOver_pullAction q hst, hπ', ?_⟩
  intro P J Θ _ I M _ N _ R a Z H hH V F g j χ
  change H.ev ((F.move (Z.pullback q) α' hπ' g).project q)
      (baseChangePointsEquiv (pullback.fst C.hom q) J.toGrp V j) (Multiplicative.ofAdd χ) =
    H.ev (F.project q) (baseChangePointsEquiv (pullback.fst C.hom q) J.toGrp V j)
      (Multiplicative.ofAdd ((weylLift a g).weightEquiv χ))
  rw [project_move q F Z α hπ hπ' g]
  exact hH (F.project q) g _ χ

end Langlands.Ngo.Hitchin
