import Langlands.Ngo.Hitchin.PointedComponentBaseChange
import Langlands.Ngo.Hitchin.PointedCentralizerComparisonProof
import Langlands.Ngo.Hitchin.SplitCameralPairProof
import Langlands.Ngo.Hitchin.MarkedSplitCameralProof
import Langlands.Ngo.Hitchin.TorusChartBaseChangeProof

/-! # Transport of a marked component to the original split cameral curve -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open Langlands.AlgebraicGeometry Langlands.GroupScheme

universe u v w

namespace Langlands.Ngo.Hitchin
namespace PointedComponentBaseChangeProof

open SplitCameralPairProof TorusChartBaseChangeProof

set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

section Families

variable {B₀ B : Scheme.{u}} {X₀ : Over B₀} {X : Over B}
  {A₀ : Over B₀} {A : Over B} {C₀ : Over X₀.left} {C : Over X.left}
  {a₀ : Parameter X₀ C₀ A₀} {a : Parameter X C A} {c : C.left ⟶ C₀.left}
  {s : A.left ⟶ A₀.left} {t : (family X A).left ⟶ (family X₀ A₀).left}

/-- Restrict a comparison of parameters to a common scheme of test points. -/
private theorem specialize (h : ComparesParameters a₀ a c s t)
    {k : Type u} [Field k] {b : Spec (.of k) ⟶ B} {b₀ : Spec (.of k) ⟶ B₀}
    (z : Over.mk b ⟶ A) (z₀ : Over.mk b₀ ⟶ A₀) (hz : z₀.left = z.left ≫ s) :
    ∃ u, ComparesParameters ((Over.pullback X₀.hom).map z₀ ≫ a₀)
      ((Over.pullback X.hom).map z ≫ a) c (𝟙 (Spec (.of k))) u := by
  have outer := (family_isPullback X z).paste_horiz h.cartesian
  rw [← hz] at outer
  have right := family_isPullback X₀ z₀
  obtain ⟨u, hu, hv⟩ := right.exists_lift (((Over.pullback X.hom).map z).left ≫ t)
    (projection X (Over.mk b)) outer.w
  refine ⟨u, IsPullback.of_right ?_ (hv.trans (Category.comp_id _).symm) right, ?_⟩
  · erw [hu, Category.id_comp]
    exact outer
  · change (((Over.pullback X.hom).map z).left ≫ a.left) ≫ c =
      u ≫ ((Over.pullback X₀.hom).map z₀).left ≫ a₀.left
    rw [Category.assoc, h.parameter_eq, ← Category.assoc u, hu, Category.assoc]

/- The coordinate calculations below adapt the cover and action comparisons in
`CameralDeltaBaseChangeProof`. Here the equations on both coordinates are needed
in addition to the equivariance of the underlying cover. -/
/-- Factor an outer pullback rectangle through its right square. -/
private lemma factor {R R₀ V U S S₀ : Scheme.{u}}
    {f : R ⟶ V} {p : R ⟶ S} {f₀ : R₀ ⟶ V} {p₀ : R₀ ⟶ S₀}
    {q : V ⟶ U} {d : S ⟶ U} {d₀ : S₀ ⟶ U}
    (h : IsPullback f p q d) (h₀ : IsPullback f₀ p₀ q d₀) (k : S ⟶ S₀) (hk : d = k ≫ d₀) :
    ∃ j : R ⟶ R₀, j ≫ f₀ = f ∧ IsPullback j p p₀ k := by
  obtain ⟨j, hj, hw⟩ := h₀.exists_lift f (p ≫ k) (by rw [Category.assoc, h.w, hk])
  refine ⟨j, hj, IsPullback.of_right ?_ hw h₀⟩
  rwa [hj, ← hk]

variable {q : X.left ⟶ X₀.left} {T₀ : Over X₀.left}
  {a' : Parameter X ((Over.pullback q).obj C₀) A}

/-- Compare the covers by pulling back first the toral map, then the splitting scheme. -/
private lemma compare_coordinates (π₀ : T₀ ⟶ C₀) (P₀ : Over X₀.left)
    (h : ComparesParameters a₀ a' (pullback.fst C₀.hom q) s t) :
    let π := (Over.pullback q).map π₀
    let P := (Over.pullback q).obj P₀
    ∃ j : (splitCameralCover X P π a').left ⟶ (splitCameralCover X₀ P₀ π₀ a₀).left,
      j ≫ toral X₀ P₀ π₀ a₀ = toral X P π a' ≫ pullback.fst T₀.hom q ∧
      j ≫ frame X₀ P₀ π₀ a₀ = frame X P π a' ≫ pullback.fst P₀.hom q ∧
      IsPullback j (param X P π a') (param X₀ P₀ π₀ a₀) s := by
  intro π P
  have ht : (family X A).hom ≫ q = t ≫ (family X₀ A₀).hom := by
    have e := congrArg (fun l => l ≫ C₀.hom) h.parameter_eq
    change (a'.left ≫ pullback.fst C₀.hom q) ≫ C₀.hom = (t ≫ a₀.left) ≫ C₀.hom at e
    rw [Category.assoc, pullback.condition, ← Category.assoc,
      show a'.left ≫ pullback.snd C₀.hom q = (family X A).hom from Over.w a',
      Category.assoc t, Over.w] at e
    exact e
  have tor := (cameral_isPullback X π a').paste_horiz (isPullback_pullback_map q π₀)
  obtain ⟨k, hk, hc⟩ := factor tor (cameral_isPullback X₀ π₀ a₀) t h.parameter_eq
  have fr := (frame_square X P π a').paste_horiz (IsPullback.of_hasPullback P₀.hom q)
  obtain ⟨j, hj, hp⟩ := factor fr (frame_square X₀ P₀ π₀ a₀) k
    (by rw [Category.assoc, ht, ← Category.assoc k, hc.w, Category.assoc])
  refine ⟨j, ?_, hj, (hp.paste_vert hc).paste_vert h.cartesian⟩
  rw [toral, ← Category.assoc, hp.w, Category.assoc, hk, toral, Category.assoc]

end Families

section Actions

open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory

/-- Project the action on the pulled-back product to the original product. -/
private lemma project_action {S S₀ : Scheme.{u}} (q : S ⟶ S₀) {G : GroupScheme S₀}
    {T : Over S₀} (σ : SchemeAction G T) :
    let H := (GroupScheme.baseChange q).obj G
    let U := (Over.pullback q).obj T
    ∃ l : (H.X ⊗ U).left ⟶ (G.X ⊗ T).left,
      l ≫ pullback.fst G.X.hom T.hom = pullback.fst H.X.hom U.hom ≫ pullback.fst G.X.hom q ∧
      l ≫ pullback.snd G.X.hom T.hom = pullback.snd H.X.hom U.hom ≫ pullback.fst T.hom q ∧
      (Lie.pullAction q σ).hom.left ≫ pullback.fst T.hom q = l ≫ σ.hom.left := by
  intro H U
  let w := baseChangePointsEquiv q G _ (fst H.X U)
  let x := ((Over.mapPullbackAdj q).homEquiv _ T).symm (snd H.X U)
  refine ⟨(lift w x).left, congrArg (fun f => f.left) (lift_fst w x),
    congrArg (fun f => f.left) (lift_snd w x), ?_⟩
  have e := Lie.pullAction_apply q σ (fst H.X U) (snd H.X U)
  rw [SchemeAction.act, lift_fst_snd, Category.id_comp] at e
  exact congrArg (fun f => f.left) e

private lemma project_map {S S₀ : Scheme.{u}} (q : S ⟶ S₀) {P T : Over S₀} (f : P ⟶ T) :
    ((Over.pullback q).map f).left ≫ pullback.fst T.hom q = pullback.fst P.hom q ≫ f.left :=
  (isPullback_pullback_map q f).w.symm

/-- The splitting coordinate changes by the deck transformation before the Weyl section
is evaluated. Both operations commute with projection. -/
private lemma intertwines_coordinates {B₀ B : Scheme.{u}} {X₀ : Over B₀} {X : Over B}
    {q : X.left ⟶ X₀.left} {A₀ : Over B₀} {A : Over B} {T₀ C₀ : Over X₀.left}
    {a₀ : Parameter X₀ C₀ A₀} {a : Parameter X ((Over.pullback q).obj C₀) A}
    {π₀ : T₀ ⟶ C₀} {G₀ : GroupScheme X₀.left} {σ₀ : SchemeAction G₀ T₀}
    (hπ₀ : σ₀.IsInvariant π₀) (hπ : (Lie.pullAction q σ₀).IsInvariant ((Over.pullback q).map π₀))
    {W : Type v} [Group W] {D : Type w} [Group D] {φ : D →* MulAut W}
    {P₀ : Over X₀.left} (F₀ : DeckSections P₀ G₀ φ) (s : A.left ⟶ A₀.left) :
    let π := (Over.pullback q).map π₀
    let P := (Over.pullback q).obj P₀
    let F := F₀.pullback q
    let σ := Lie.pullAction q σ₀
    ∀ j : (splitCameralCover X P π a).left ⟶ (splitCameralCover X₀ P₀ π₀ a₀).left,
      j ≫ toral X₀ P₀ π₀ a₀ = toral X P π a ≫ pullback.fst T₀.hom q →
      j ≫ frame X₀ P₀ π₀ a₀ = frame X P π a ≫ pullback.fst P₀.hom q →
      j ≫ param X₀ P₀ π₀ a₀ = param X P π a ≫ s →
      ∀ g, (splitCameralAction X a π F σ hπ g).asIso.hom.left ≫ j =
        j ≫ (splitCameralAction X₀ a₀ π₀ F₀ σ₀ hπ₀ g).asIso.hom.left := by
  intro π P F σ j ht hf hp g
  have hd : (F.deck g.right).asIso.hom.left ≫ pullback.fst P₀.hom q =
      pullback.fst P₀.hom q ≫ (F₀.deck g.right).asIso.hom.left :=
    project_map q (F₀.deck g.right).asIso.hom
  have hw : (F.coord g.left).left ≫ pullback.fst G₀.X.hom q =
      pullback.fst P₀.hom q ≫ (F₀.coord g.left).left := project_map q (F₀.coord g.left)
  apply coordinate_ext X₀ P₀ π₀ a₀
  · rw [Category.assoc, hp, ← Category.assoc, act_param, Category.assoc j, act_param, hp]
  · obtain ⟨l, hl, hl', he⟩ := act_toral X₀ π₀ F₀ σ₀ hπ₀ a₀ g
    obtain ⟨k, hk, hk', he'⟩ := act_toral X π F σ hπ a g
    obtain ⟨m, hm, hm', hmσ⟩ := project_action q σ₀
    have e : j ≫ l = k ≫ m := by
      apply pullback.hom_ext
      · rw [Category.assoc, hl, ← Category.assoc, hf, Category.assoc k, hm]
        erw [← Category.assoc k, hk, Category.assoc (frame X P π a),
          Category.assoc (frame X P π a), Category.assoc (F.deck g.right).asIso.hom.left,
          hw, ← Category.assoc (F.deck g.right).asIso.hom.left, hd, Category.assoc]
      · rw [Category.assoc, hl', ht, Category.assoc k, hm', ← Category.assoc k, hk']
    rw [Category.assoc, ht, ← Category.assoc, he', Category.assoc j, he,
      ← Category.assoc j, e, Category.assoc, hmσ, Category.assoc]
  · rw [Category.assoc, hf, ← Category.assoc, act_frame, Category.assoc j,
      act_frame, ← Category.assoc j, hf, Category.assoc, hd]
    simp only [P, frame, Category.assoc]

end Actions

private theorem project_component
    {B₀ B : Scheme.{u}} {X₀ : Over B₀} {X : Over B} {q : X.left ⟶ X₀.left}
    {T₀ C₀ P₀ : Over X₀.left} {π₀ : T₀ ⟶ C₀} {G₀ : GroupScheme X₀.left}
    {σ₀ : SchemeAction G₀ T₀} (hπ₀ : σ₀.IsInvariant π₀)
    {hπ : (Lie.pullAction q σ₀).IsInvariant ((Over.pullback q).map π₀)}
    {W : Type v} [Group W] {D : Type w} [Group D] {φ : D →* MulAut W}
    {F₀ : DeckSections P₀ G₀ φ}
    {k : Type u} [Field k] {b : Spec (.of k) ⟶ B} {b₀ : Spec (.of k) ⟶ B₀}
    {a₀ : Parameter X₀ C₀ (Over.mk b₀)}
    {a : Parameter X ((Over.pullback q).obj C₀) (Over.mk b)}
    {u : (family X (Over.mk b)).left ⟶ (family X₀ (Over.mk b₀)).left}
    (hu : ComparesParameters a₀ a (pullback.fst C₀.hom q) (𝟙 (Spec (.of k))) u)
    {t : Spec (.of k) ⟶ ((Over.pullback q).obj T₀).left}
    {r : Spec (.of k) ⟶ ((Over.pullback q).obj P₀).left}
    {L : Subgroup (SemidirectProduct W D φ) × Subgroup (SemidirectProduct W D φ)}
    (hp : IsSplitCameralPair X ((Over.pullback q).map π₀) (F₀.pullback q)
      (Lie.pullAction q σ₀) hπ a t r L) :
    Nonempty (SplitComponent X₀ π₀ F₀ σ₀ hπ₀ a₀
      (t ≫ pullback.fst T₀.hom q) (r ≫ pullback.fst P₀.hom q) L) := by
  let P := (Over.pullback q).obj P₀
  let π := (Over.pullback q).map π₀
  let τ₀ := splitCameralAction X₀ a₀ π₀ F₀ σ₀ hπ₀
  obtain ⟨A⟩ := hp.exists_component
  obtain ⟨j, ht, hr, hj⟩ := compare_coordinates π₀ P₀ hu
  have hact := intertwines_coordinates (a₀ := a₀) (a := a) hπ₀ hπ F₀ (𝟙 _) j ht hr hj.w
  have : IsIso j := hj.isIso_fst_of_isIso (inferInstanceAs (IsIso (𝟙 (Spec (.of k)))))
  have : IsNoetherian (splitCameralCover X P π a).left := hp.1
  have : IsReduced (splitCameralCover X P π a).left := hp.2.1
  have : IsNoetherian (splitCameralCover X₀ P₀ π₀ a₀).left :=
    stacks_isNoetherian_of_locallyOfFiniteType (inv j)
  have : IsReduced (splitCameralCover X₀ P₀ π₀ a₀).left :=
    isReduced_of_isOpenImmersion (inv j)
  have : IsFinite A.ν := A.normal.1
  have hn : IsCurveNormalization (A.ν ≫ j) := (isCurveNormalization_iff _).mpr
    ⟨inferInstance, A.normal.2.1, A.normal.isBirational.comp (isBirational_of_iso (asIso j))⟩
  have he (g) : (underlyingAction A.τ g).asIso.hom ≫ A.ν ≫ j =
      (A.ν ≫ j) ≫ (τ₀ g).asIso.hom.left := by
    change (A.τ g).asIso.hom.left ≫ A.ν ≫ j = _
    rw [← Category.assoc, A.comm, Category.assoc, hact, Category.assoc]
  obtain ⟨τ, hτ, hpair⟩ := transport τ₀ (underlyingAction A.τ) (A.ν ≫ j)
    (A.ν ≫ j) he (Iso.refl _) (Category.id_comp _) A.point
  refine ⟨⟨A.Z, A.noeth, A.ν ≫ j, hn, A.z, ?_, τ, hτ, ?_⟩⟩
  · change (A.z ≫ A.ν ≫ j) ≫ param X₀ P₀ π₀ a₀ = _ ∧
        (A.z ≫ A.ν ≫ j) ≫ toral X₀ P₀ π₀ a₀ = _ ∧
        (A.z ≫ A.ν ≫ j) ≫ frame X₀ P₀ π₀ a₀ = _
    rw [← Category.assoc A.z A.ν j]
    refine ⟨?_, ?_, ?_⟩
    · erw [Category.assoc _ j, hj.w, Category.comp_id]
      exact A.marked.1
    · rw [Category.assoc _ j, ht, ← Category.assoc]
      exact congrArg (· ≫ pullback.fst T₀.hom q) A.marked.2.1
    · rw [Category.assoc _ j, hr, ← Category.assoc]
      exact congrArg (· ≫ pullback.fst P₀.hom q) A.marked.2.2
  · exact hpair.trans A.pair

end PointedComponentBaseChangeProof

open PointedComponentBaseChangeProof TorusChartBaseChangeProof

set_option maxHeartbeats 2000000 in
theorem pointedComponentBaseChange : PointedComponentBaseChangeStatement.{u,v,w} := by
  intro B₀ B X₀ X _ _ A₀ A q T₀ C₀ P₀ π₀ rs₀ a₀ a s t hc G₀ σ₀ hπ₀ W _ D _ φ F₀
    rs π σ l hl x hπ r S L hmono k _ _ z v₀ z₀ hz a' t' r' pair
  let b := z ≫ (pointedSpace X rs a π x).hom
  let y : Over.mk b ⟶ pointedSpace X rs a π x := Over.homMk z rfl
  obtain ⟨u, ⟨_, hu, _⟩, _⟩ := pointedCentralizerComparison B₀ B X₀ X A₀ A C₀ _ _
    a₀ a _ s t hc rs₀ rs l hl π x
  obtain ⟨u', hu'⟩ := specialize hu y z₀ hz
  refine ⟨project_component hπ₀ hu' (hmono.geometric k b y), ?_⟩
  obtain ⟨he, hreg⟩ := MarkedSplitCameralProof.pointed_value X rs a π x
  change Set.range (((z ≫ pointedToralLift X rs a π x) ≫ pullback.fst T₀.hom q) ≫
    π₀.left) ⊆ (rs₀ : Set C₀.left)
  rw [Category.assoc, (isPullback_pullback_map q π₀).w, ← Category.assoc,
    Category.assoc z, he]
  rintro _ ⟨y, rfl⟩
  exact hreg ⟨z y, rfl⟩

end Langlands.Ngo.Hitchin
