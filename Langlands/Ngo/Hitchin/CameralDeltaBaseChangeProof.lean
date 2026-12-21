import Langlands.Ngo.Hitchin.CameralDeltaBaseChange
import Langlands.Ngo.Hitchin.DeltaExtensionProof
import Langlands.Ngo.Hitchin.ParameterBaseChangeProof
import Langlands.Ngo.Hitchin.SplitCameralPairProof
import Langlands.Ngo.Hitchin.TorusChartBaseChangeProof
import Langlands.Ngo.DeltaStrataProof

/-! # Base change of the split cameral family and its normalization defect -/

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open Langlands.AlgebraicGeometry Langlands.GroupScheme

universe u v w z

namespace Langlands.Ngo.Hitchin
namespace CameralDeltaBaseChangeProof

open SplitCameralPairProof TorusChartBaseChangeProof

section Families

variable {B₀ B : Scheme.{u}} {X₀ : Over B₀} {X : Over B}
  {A₀ : Over B₀} {A : Over B} {C₀ : Over X₀.left} {C : Over X.left}
  {a₀ : Parameter X₀ C₀ A₀} {a : Parameter X C A} {c : C.left ⟶ C₀.left}
  {s : A.left ⟶ A₀.left} {t : (family X A).left ⟶ (family X₀ A₀).left}

/-- A commutative square of regular inclusions restricts the cartesian family comparison. -/
private lemma restrict [Smooth X₀.hom] [Smooth X.hom] (h : ComparesParameters a₀ a c s t)
    {rs : C.left.Opens} {rs₀ : C₀.left.Opens}
    {r : (regularBase X rs a).left ⟶ (regularBase X₀ rs₀ a₀).left}
    (hr : r ≫ (regularInclusion X₀ rs₀ a₀).left = (regularInclusion X rs a).left ≫ s) :
    ∃ u, ComparesParameters (regularParameter X₀ rs₀ a₀) (regularParameter X rs a) c r u := by
  let j := regularInclusion X rs a
  have outer := (family_isPullback X j).paste_horiz h.cartesian
  rw [← hr] at outer
  have right := family_isPullback X₀ (regularInclusion X₀ rs₀ a₀)
  obtain ⟨u, hu, hv⟩ := right.exists_lift (((Over.pullback X.hom).map j).left ≫ t)
    (projection X (regularBase X rs a) ≫ r) (by rw [outer.w, Category.assoc])
  refine ⟨u, IsPullback.of_right ?_ hv right, ?_⟩
  · rw [hu]
    exact outer
  · change (((Over.pullback X.hom).map j).left ≫ a.left) ≫ c =
      u ≫ ((Over.pullback X₀.hom).map (regularInclusion X₀ rs₀ a₀)).left ≫ a₀.left
    rw [Category.assoc, h.parameter_eq, ← Category.assoc u, hu, Category.assoc]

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
private lemma compare_covers (π₀ : T₀ ⟶ C₀) (P₀ : Over X₀.left)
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

set_option maxHeartbeats 800000 in
/-- The splitting coordinate changes by the deck transformation before the Weyl section
is evaluated. Both operations commute with projection. -/
private lemma intertwines {B₀ B : Scheme.{u}} {X₀ : Over B₀} {X : Over B}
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

section Defects

variable {G : Type v} [Group G] {L : Type w} [AddCommGroup L]
    [Module.Free ℤ L] [Module.Finite ℤ L]
    {U Y U₀ Y₀ : Scheme.{u}} {f : Y ⟶ U} {f₀ : Y₀ ⟶ U₀}
    {ρ : G →* Aut (Over.mk f)} {ρ₀ : G →* Aut (Over.mk f₀)}
    {K : Type u} [Field K] [IsAlgClosed K]

/-- Pull back a normalization along an isomorphism of geometric fibres. The normal
scheme and its action can be kept unchanged. -/
private lemma defects_subset [LocallyOfFiniteType f₀] [QuasiCompact f₀]
    {a : Spec (.of K) ⟶ U} {a₀ : Spec (.of K) ⟶ U₀}
    (e : pullback f a ≅ pullback f₀ a₀) (hp : e.hom ≫ pullback.snd f₀ a₀ = pullback.snd f a)
    (he : ∀ g, (fibreAction f ρ K a g).asIso.hom ≫ e.hom =
      e.hom ≫ (fibreAction f₀ ρ₀ K a₀ g).asIso.hom) (κ : G →* (L ≃ₗ[ℤ] L)) :
    fibreNormalizationDefects f₀ ρ₀ κ K a₀ ⊆ fibreNormalizationDefects f ρ κ K a := by
  have : IsNoetherian (pullback f₀ a₀) :=
    stacks_isNoetherian_of_locallyOfFiniteType (pullback.snd f₀ a₀)
  have h : IsPullback e.hom (pullback.snd f a) (pullback.snd f₀ a₀)
      (Spec.map (CommRingCat.ofHom (algebraMap K K))) := by
    rw [Algebra.algebraMap_self, CommRingCat.ofHom_id, Spec.map_id]
    exact IsPullback.of_horiz_isIso ⟨hp.trans (Category.comp_id _).symm⟩
  rintro n ⟨Z, ξ, hξ, σ, hσ, rfl⟩
  have : IsFinite ξ := hξ.1
  have hq : IsPullback (𝟙 Z) (ξ ≫ e.inv) ξ e.hom :=
    IsPullback.of_horiz_isIso ⟨by simp⟩
  have hσ' (g : G) : (σ g).asIso.hom ≫ ξ ≫ e.inv =
      (ξ ≫ e.inv) ≫ (fibreAction f ρ K a g).asIso.hom := by
    rw [← cancel_mono e.hom, Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id,
      hσ, Category.assoc, he, ← Category.assoc, Category.assoc ξ, Iso.inv_hom_id, Category.comp_id]
  refine ⟨Z, _, DefectExtension.ascends h hξ hq, σ, hσ', ?_⟩
  obtain ⟨E, hE⟩ := DefectExtension.sections_equivariant h hq
  exact DefectExtension.defect_eq _ ξ _ σ hσ (fibreAction_hom f₀ ρ₀ K a₀)
    _ _ _ σ hσ' (fibreAction_hom f ρ K a) κ E (fun g =>
      hE (hσ g) (fibreAction_hom f₀ ρ₀ K a₀ g) (hσ' g) (fibreAction_hom f ρ K a g) (he g)
        (by rw [Category.comp_id, Category.id_comp]))

/-- Pasting over a geometric point yields equivariantly isomorphic fibres.
Each defect value transports in both directions, even if the sets are empty. -/
private lemma fibre_eq [LocallyOfFiniteType f₀] [QuasiCompact f₀]
    {r : U ⟶ U₀} {p : Y ⟶ Y₀} (h : IsPullback p f f₀ r)
    (he : ∀ g, (ρ g).asIso.hom.left ≫ p = p ≫ (ρ₀ g).asIso.hom.left)
    (κ : G →* (L ≃ₗ[ℤ] L)) (a : Spec (.of K) ⟶ U) :
    fibrewiseNormalizationDefect f ρ κ K a = fibrewiseNormalizationDefect f₀ ρ₀ κ K (a ≫ r) := by
  have : LocallyOfFiniteType f := MorphismProperty.of_isPullback h inferInstance
  have : QuasiCompact f := MorphismProperty.of_isPullback h inferInstance
  have outer := (IsPullback.of_hasPullback f a).paste_horiz h
  let e := outer.isoPullback
  have h₁ : e.hom ≫ pullback.fst f₀ (a ≫ r) = pullback.fst f a ≫ p := outer.isoPullback_hom_fst
  have h₂ : e.hom ≫ pullback.snd f₀ (a ≫ r) = pullback.snd f a := outer.isoPullback_hom_snd
  have equiv (g : G) : (fibreAction f ρ K a g).asIso.hom ≫ e.hom =
      e.hom ≫ (fibreAction f₀ ρ₀ K (a ≫ r) g).asIso.hom := by
    apply pullback.hom_ext
    · rw [Category.assoc, h₁, fibreAction_fst_assoc, he, Category.assoc e.hom,
        fibreAction_fst, ← Category.assoc e.hom, h₁, Category.assoc]
    · rw [Category.assoc, h₂, fibreAction_hom, Category.assoc, fibreAction_hom, h₂]
  apply congrArg sInf
  refine Set.Subset.antisymm (defects_subset e.symm ?_ ?_ κ) (defects_subset e h₂ equiv κ)
  · exact (e.inv_comp_eq).mpr h₂.symm
  · intro g
    change _ ≫ e.inv = e.inv ≫ _
    rw [e.comp_inv_eq, Category.assoc, equiv, Iso.inv_hom_id_assoc]

end Defects

end CameralDeltaBaseChangeProof

open CameralDeltaBaseChangeProof
open Langlands.AlgebraicGeometry.SchemeFiberGeometry (componentCountGeometricPoint)

set_option maxHeartbeats 1000000 in
/-- Split cameral families are equivariant pullbacks under ground change and reindexing,
with the same defect on geometric points and at the underlying scheme points. -/
theorem cameralDeltaBaseChange : CameralDeltaBaseChangeStatement.{u,v,w,z} := by
  intro B₀ B X₀ X _ _ _ b q h A₀ A f T₀ C₀ π₀ _ rs₀ a₀ G₀ σ₀ hπ₀ W _ _ D _ _ φ P₀ _ F₀
    L _ _ _ κ c rs a π σ P F r hr
  have hπ : σ.IsInvariant π := TorusChartBaseChangeProof.pullAction_isInvariant q hπ₀
  refine ⟨hπ, ?_⟩
  intro Y₀ Y α₀ α Δ₀ Δ
  obtain ⟨t, ht⟩ := restrict (changedParameter_compares h f a₀) hr.w
  obtain ⟨p, htor, hfr, hp⟩ := compare_covers π₀ P₀ ht
  have he : ∀ g, (α g).asIso.hom.left ≫ p = p ≫ (α₀ g).asIso.hom.left :=
    intertwines (a₀ := regularParameter X₀ rs₀ a₀) (a := regularParameter X rs a)
      hπ₀ hπ F₀ r p htor hfr hp.w
  have : LocallyOfFiniteType Y₀.hom := inferInstanceAs (LocallyOfFiniteType
    ((splitCameralCover X₀ P₀ π₀ (regularParameter X₀ rs₀ a₀)).hom ≫
      projection X₀ (regularBase X₀ rs₀ a₀)))
  have : QuasiCompact Y₀.hom := inferInstanceAs (QuasiCompact
    ((splitCameralCover X₀ P₀ π₀ (regularParameter X₀ rs₀ a₀)).hom ≫
      projection X₀ (regularBase X₀ rs₀ a₀)))
  have geom (K : Type u) [Field K] [IsAlgClosed K]
      (s : Spec (.of K) ⟶ (regularBase X rs a).left) : Δ K s = Δ₀ K (s ≫ r) :=
    fibre_eq (f := Y.hom) (f₀ := Y₀.hom) (ρ := α) (ρ₀ := α₀) hp he κ s
  refine ⟨⟨p, hp, he⟩, geom, fun x => ?_⟩
  have inv₀ := cameralDeltaExtensionInvariant B₀ X₀ A₀ T₀ C₀ π₀ rs₀ G₀ σ₀ hπ₀ a₀ W D φ P₀ F₀ L κ
  let K := AlgebraicClosure ((regularBase X rs a).left.residueField x)
  have eq := deltaAtPoint_closedPoint Δ₀ inv₀ K (componentCountGeometricPoint x ≫ r)
  exact (geom K (componentCountGeometricPoint x)).trans (eq.symm.trans
    (congrArg (fun y => deltaAtPoint _ Δ₀ (r y)) (componentCountGeometricPoint_closedPoint x)))

end Langlands.Ngo.Hitchin
