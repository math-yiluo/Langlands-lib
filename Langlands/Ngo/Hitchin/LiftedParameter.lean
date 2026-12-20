import Langlands.Ngo.Hitchin.InducedModification
import Langlands.GroupScheme.RelativeIdentityComponent.BaseChange
import WeilConjectures.Mathlib.AlgebraicGeometry.Morphisms.FormallyUnramified

/-! # Lifting the marked parameter to one sheet of a finite cover -/

noncomputable section
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace
open Scheme.IdealSheafData
open Langlands.GroupScheme.RelativeIdentityComponent
open scoped CategoryTheory.Obj CategoryTheory.MonObj

namespace Langlands.Ngo.Hitchin

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000

variable {X Y D S T : Scheme.{u}}

/-- A global function equal to the given one along `a`, restricting to
one on every scheme disjoint from the image of `a`. -/
structure ExtendsByOne (a : D ⟶ X) (t : Γ(D, ⊤)) (s : Γ(X, ⊤)) : Prop where
  on_image : a.appTop s = t
  off_image : ∀ {T : Scheme.{u}} (f : T ⟶ X),
    Disjoint (Set.range f) (Set.range a) → f.appTop s = 1

namespace ExtendsByOne

private lemma restrict_eq {U : X.Opens} {s r : Γ(X, ⊤)}
    (h : X.presheaf.map (homOfLE (x := U) le_top).op s =
      X.presheaf.map (homOfLE (x := U) le_top).op r)
    (f : T ⟶ X) (hf : Set.range f ⊆ U) : f.appTop s = f.appTop r := by
  have he : U.ι.appTop s = U.ι.appTop r := by
    rw [Scheme.Opens.ι_appTop]
    have hi : U.ι ''ᵁ ⊤ ≤ U := by simp
    have e := congrArg (X.presheaf.map (homOfLE hi).op) h
    simpa only [← CommRingCat.comp_apply, ← Functor.map_comp, ← op_comp, homOfLE_comp] using! e
  have hf' : Set.range f ⊆ Set.range U.ι := by rwa [Scheme.Opens.range_ι]
  rw [← IsOpenImmersion.lift_fac U.ι f hf', Scheme.Hom.comp_appTop,
    CommRingCat.comp_apply, CommRingCat.comp_apply, he]

/-- Extend along a section whose image is open and closed. -/
theorem exists_of_section (a : D ⟶ X) [IsOpenImmersion a] [IsClosedImmersion a]
    (p : X ⟶ D) (ha : a ≫ p = 𝟙 _) (t : Γ(D, ⊤)) :
    ∃ s, ExtendsByOne a t s := by
  let U : X.Opens := a.opensRange
  let V : X.Opens := ⟨(Set.range a)ᶜ, a.isClosedEmbedding.isClosed_range.isOpen_compl⟩
  let W : Bool → X.Opens := fun i => if i then U else V
  let b (i : Bool) : Γ(X, W i) :=
    X.presheaf.map (homOfLE le_top).op (if i then p.appTop t else 1)
  have hc : (⊤ : X.Opens) ≤ ⨆ i, W i := by
    intro x _
    apply Opens.mem_iSup.mpr
    by_cases h : x ∈ Set.range a
    · exact ⟨true, h⟩
    · exact ⟨false, h⟩
  have hi : U ⊓ V = ⊥ := by
    ext x
    exact iff_false_intro fun h => h.2 h.1
  have hcompat : TopCat.Presheaf.IsCompatible X.presheaf W b := by
    intro i j
    by_cases h : i = j
    · subst j
      congr 2
    · have hdis : W i ⊓ W j = ⊥ := by
        cases i <;> cases j
        · exact (h rfl).elim
        · exact (inf_comm V U).trans hi
        · exact hi
        · exact (h rfl).elim
      have : Subsingleton Γ(X, W i ⊓ W j) := by rw [hdis]; infer_instance
      exact Subsingleton.elim _ _
  obtain ⟨s, hs, -⟩ := TopCat.Sheaf.existsUnique_gluing' X.sheaf W ⊤
    (fun _ => homOfLE le_top) hc b hcompat
  refine ⟨s, ?_, ?_⟩
  · have e := restrict_eq (U := U) (r := p.appTop t) (hs true) a (Set.Subset.rfl)
    rw [e, ← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop, ha]
    simp
  · intro T f hf
    have e := restrict_eq (U := V) (r := 1) (hs false) f
      (fun _ hy => fun ha' => Set.disjoint_left.mp hf hy ha')
    exact e.trans (map_one _)

variable {a : D ⟶ X} {t : Γ(D, ⊤)} {s : Γ(X, ⊤)}

theorem pullback (h : ExtendsByOne a t s) {a' : S ⟶ Y} {f : Y ⟶ X} {g : S ⟶ D}
    (sq : IsPullback a' g f a) : ExtendsByOne a' (g.appTop t) (f.appTop s) where
  on_image := by
    rw [← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop, sq.w,
      Scheme.Hom.comp_appTop, CommRingCat.comp_apply, h.on_image]
  off_image b hb := by
    change (b ≫ f).appTop s = _
    apply h.off_image
    rw [range_of_isPullback sq] at hb
    apply Set.disjoint_left.mpr
    rintro _ ⟨y, rfl⟩ hy
    exact Set.disjoint_left.mp hb (Set.mem_range_self y) hy

/-- Extension by one adds no points or infinitesimal structure to the zero scheme. -/
theorem cutsOut [IsOpenImmersion a] (h : ExtendsByOne a t s)
    {d : S ⟶ D} (hd : CutsOut d t) : CutsOut (d ≫ a) s := by
  intro T f
  constructor
  · intro hf
    have hr : Set.range f ⊆ Set.range a := by
      rintro _ ⟨y, rfl⟩
      by_contra hy
      have e := h.off_image (T.fromSpecResidueField y ≫ f) (by
        apply Set.disjoint_left.mpr
        rintro _ ⟨z, rfl⟩
        simpa only [Scheme.Hom.comp_apply, Scheme.fromSpecResidueField_apply] using hy)
      rw [Scheme.Hom.comp_appTop, CommRingCat.comp_apply, hf, map_zero] at e
      exact zero_ne_one e
    let b := IsOpenImmersion.lift a f hr
    have hb : b ≫ a = f := IsOpenImmersion.lift_fac _ _ _
    have he : b.appTop t = 0 := by
      rw [← h.on_image, ← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop, hb, hf]
    obtain ⟨l, hl⟩ := (hd T b).mp he
    exact ⟨l, by rw [← Category.assoc, hl, hb]⟩
  · rintro ⟨l, rfl⟩
    rw [← Category.assoc, Scheme.Hom.comp_appTop, CommRingCat.comp_apply, h.on_image]
    exact (hd _ _).mpr ⟨l, rfl⟩

/-- A unit on the chosen sheet extends to a unit. -/
theorem isUnit (h : ExtendsByOne a t s) (ht : IsUnit t) : IsUnit s := by
  apply Scheme.isUnit_of_basicOpen_eq_top
  apply top_unique
  intro x _
  by_cases hx : x ∈ Set.range a
  · obtain ⟨y, rfl⟩ := hx
    change y ∈ a ⁻¹ᵁ X.basicOpen s
    rw [Scheme.preimage_basicOpen_top, h.on_image, D.basicOpen_of_isUnit ht]
    trivial
  · let f := X.fromSpecResidueField x
    have hf : Disjoint (Set.range f) (Set.range a) := by
      rw [show Set.range f = {x} from X.range_fromSpecResidueField x]
      exact Set.disjoint_singleton_left.mpr hx
    let y := IsLocalRing.closedPoint (X.residueField x)
    have hy : y ∈ f ⁻¹ᵁ X.basicOpen s := by
      rw [Scheme.preimage_basicOpen_top, h.off_image f hf, Scheme.basicOpen_one]
      trivial
    change f y ∈ X.basicOpen s at hy
    rwa [show f y = x from X.fromSpecResidueField_apply x y] at hy

end ExtendsByOne

/-- The functorial equation of a closed immersion determines its ideal sheaf. -/
theorem CutsOut.ker_eq {d : S ⟶ D} [IsClosedImmersion d] {t : Γ(D, ⊤)} (h : CutsOut d t) :
    d.ker = .ofIdealTop (Ideal.span {t}) := by
  apply le_antisymm
  · obtain ⟨l, hl⟩ := (h _ (D.zeroLocusSubschemeι {t})).mp
      (Scheme.zeroLocusSubschemeι_appTop (Set.mem_singleton t))
    have e := Scheme.Hom.le_ker_comp l d
    rw [hl] at e
    exact e.trans (ker_subschemeι _).le
  · apply ofIdealTop_span_le_ker
    rintro _ (rfl : _ = t)
    exact (h S d).mpr ⟨𝟙 _, Category.id_comp _⟩

namespace MarkedModification

variable {p : X ⟶ Y} {Q : ModificationSquare Y} {z : S ⟶ Y}
  (M : MarkedModification z Q)

/-- The section of the base change associated to a lift of a test. -/
def sheet {A : Over Y} {l : A.left ⟶ X} (hl : l ≫ p = A.hom) :
    A.left ⟶ ((Over.pullback p).obj A).left :=
  pullback.lift (𝟙 _) l ((Category.id_comp _).trans hl.symm)

section Sheet
variable {A B : Over Y} {l : A.left ⟶ X} (hl : l ≫ p = A.hom)

@[reassoc] lemma sheet_fst : sheet hl ≫ pullback.fst A.hom p = 𝟙 _ :=
  pullback.lift_fst _ _ _

@[reassoc] lemma sheet_snd : sheet hl ≫ pullback.snd A.hom p = l :=
  pullback.lift_snd _ _ _

theorem sheet_cartesian (b : B ⟶ A) :
    IsPullback (sheet (l := b.left ≫ l) (by rw [Category.assoc, hl, Over.w]))
      b.left ((Over.pullback p).map b).left (sheet hl) := by
  apply IsPullback.of_right _ _ (overPullback_isPullback p b).flip
  · rw [sheet_fst, sheet_fst]
    exact IsPullback.id_horiz _
  · apply pullback.hom_ext
    · rw [Category.assoc, (overPullback_isPullback p b).w, sheet_fst_assoc,
        Category.assoc, sheet_fst, Category.comp_id]
    · rw [Category.assoc, show ((Over.pullback p).map b).left ≫ pullback.snd A.hom p =
        pullback.snd B.hom p from Over.w ((Over.pullback p).map b),
        sheet_snd, Category.assoc, sheet_snd]

theorem sheet_open [Etale (pullback.fst A.hom p)] : IsOpenImmersion (sheet hl) := by
  have : IsOpenImmersion (sheet hl ≫ pullback.fst A.hom p) := by rw [sheet_fst]; infer_instance
  exact FormallyUnramified.isOpenImmersion_of_comp (pullback.fst A.hom p) _

end Sheet

variable {l : Q.D.left ⟶ X} (hl : l ≫ p = Q.D.hom)

include hl in
lemma lift_comp : (M.d ≫ l) ≫ p = z := by
  rw [Category.assoc, hl, M.cartesian.w, Category.id_comp]

lemma lift_cartesian :
    IsPullback (𝟙 S) (M.d ≫ sheet hl) (M.d ≫ l) (pullback.snd Q.D.hom p) := by
  apply IsPullback.of_bot _ _ (IsPullback.of_hasPullback Q.D.hom p).flip
  · rw [Category.assoc, sheet_fst, Category.comp_id, M.lift_comp hl]
    exact M.cartesian.flip
  · rw [Category.id_comp, Category.assoc, sheet_snd]

variable [IsClosedImmersion z] [IsSeparated p]

include hl in
private theorem lift_closed : IsClosedImmersion (M.d ≫ l) := by
  have : IsClosedImmersion ((M.d ≫ l) ≫ p) := by rw [M.lift_comp hl]; infer_instance
  exact IsClosedImmersion.of_comp _ p

include hl in
private theorem lift_open_piece :
    (M.d ≫ l).ker.comap ((Over.pullback p).obj Q.U).hom = ⊤ := by
  have := M.lift_closed hl
  apply (support_eq_bot_iff _).mp
  rw [support_comap]
  ext x
  change pullback.snd Q.U.hom p x ∈ ((M.d ≫ l).ker.support : Set X) ↔ False
  rw [Scheme.Hom.support_ker, (M.d ≫ l).isClosedEmbedding.isClosed_range.closure_eq]
  apply iff_false_intro
  rintro ⟨y, hy⟩
  have h : z y ∈ Set.range Q.U.hom := by
    refine ⟨pullback.fst Q.U.hom p x, ?_⟩
    rw [← Scheme.Hom.comp_apply, pullback.condition, Scheme.Hom.comp_apply, ← hy,
      ← Scheme.Hom.comp_apply, M.lift_comp hl]
  rw [M.complement] at h
  exact h (Set.mem_range_self _)

private theorem lift_etale_piece [IsOpenImmersion (sheet hl)]
    {s : Γ(((Over.pullback p).obj Q.D).left, ⊤)} (hs : ExtendsByOne (sheet hl) M.t s) :
    (M.d ≫ l).ker.comap ((Over.pullback p).obj Q.D).hom = .ofIdealTop (Ideal.span {s}) := by
  have := M.lift_closed hl
  have hpb := M.lift_cartesian hl
  have : IsClosedImmersion (M.d ≫ sheet hl) :=
    MorphismProperty.of_isPullback hpb inferInstance
  refine (Multidegree.ker_comap hpb).trans ?_
  exact (hs.cutsOut M.equation).ker_eq

private theorem point_ideal {k : Type u} [Field k] (x : Spec (.of k) ⟶ X)
    [IsClosedImmersion x] :
    ∃ (y : X) (hy : IsClosed {y}), x.ker = vanishingIdeal (X := X) ⟨{y}, hy⟩ := by
  let y := x (IsLocalRing.closedPoint k)
  have hr : Set.range x = {y} := Set.range_eq_singleton_iff.mpr fun a =>
    congrArg x (Subsingleton.elim a _)
  have hy : IsClosed {y} := hr ▸ x.isClosedEmbedding.isClosed_range
  refine ⟨y, hy, ?_⟩
  rw [← map_bot, ← Scheme.nilradical_eq_bot, ← vanishingIdeal_top, map_vanishingIdeal]
  congr 1
  ext1
  rw [Closeds.coe_closure, Closeds.coe_top, Set.image_univ, hr, hy.closure_eq]
  rfl

/-- A marked equation and a lift over the étale piece give a parameter for
one point of the cover. On the overlap this is the original unit on the
chosen sheet and one on its complement. -/
theorem exists_pointParameter {k : Type u} [Field k] {z : Spec (.of k) ⟶ Y}
    [IsClosedImmersion z] (M : MarkedModification z Q)
    {l : Q.D.left ⟶ X} (hl : l ≫ p = Q.D.hom) [IsOpenImmersion (sheet hl)]
    {J : CommGroupScheme Y} (E : UnitRestriction p J) :
    ∃ g : Q.K ⟶ J.X, E.IsPointParameter Q g ∧
      ExtendsByOne (sheet (A := Q.K) (p := p) (l := Q.j.left ≫ l)
        (by rw [Category.assoc, hl, Over.w])) M.u (E.points Q.K g) := by
  have : IsClosedImmersion (sheet hl ≫ pullback.fst Q.D.hom p) := by
    rw [sheet_fst]
    infer_instance
  have : IsClosedImmersion (sheet hl) :=
    IsClosedImmersion.of_comp _ (pullback.fst Q.D.hom p)
  obtain ⟨s, hs⟩ := ExtendsByOne.exists_of_section (sheet hl) _ (sheet_fst hl) M.t
  have hu := hs.pullback (sheet_cartesian hl Q.j)
  rw [← M.unit_eq] at hu
  let u := (hu.isUnit M.u.isUnit).unit
  refine ⟨(E.points Q.K).symm u, ?_, ?_⟩
  · have := M.lift_closed hl
    obtain ⟨x, hx, he⟩ := point_ideal (M.d ≫ l)
    refine ⟨x, hx, s, ?_⟩
    dsimp only
    rw [← he, MulEquiv.apply_symm_apply]
    exact ⟨M.lift_open_piece hl, M.lift_etale_piece hl hs, rfl⟩
  · rw [MulEquiv.apply_symm_apply]
    exact hu

end MarkedModification
end Langlands.Ngo.Hitchin
