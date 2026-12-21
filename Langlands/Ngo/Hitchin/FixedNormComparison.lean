import Langlands.Ngo.Hitchin.InducedAction
import Langlands.Ngo.Hitchin.NormComparison

/-! # Character evaluation of the algebraic norm -/

noncomputable section
universe u v w d e f
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open Langlands.GroupScheme
open scoped CategoryTheory.MonObj CategoryTheory.Obj

namespace Langlands.Ngo.Hitchin.UnitRestriction

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000

open MarkedModification RegularTorusFrame

section Evaluation
variable {Y Z : Scheme.{u}} {p : Z ⟶ Y} {J K : CommGroupScheme Y}
  {G : Type v} [Group G] [Fintype G] {I : Type w} [Fintype I]
  {N : Type d} [AddCommGroup N] {L : Type e} {M : Type f} [AddCommGroup M]
  (E : UnitRestriction p J) (σ : G →* Aut (Over.mk p))
  (D : PowerCoordinates J K I) (b : Module.Basis I ℤ N)
  (R : RootDatum L M N) (ρ : Representation ℤ G N)
  {V : Over Y}

/-- Values on all lifts over varying tests separate restricted units. -/
theorem sheet_ext {x y : V ⟶ J.X} (h : ∀ {U : Over Y} (t : U ⟶ V) (l : U ⟶ Over.mk p),
    E.sheetValue (sheet (p := p) (A := U) (l := l.left) (Over.w l)) (t ≫ x) =
    E.sheetValue (sheet (p := p) (A := U) (l := l.left) (Over.w l)) (t ≫ y)) : x = y := by
  let U := Over.mk (pullback.fst V.hom p ≫ V.hom)
  let t : U ⟶ V := Over.homMk (pullback.fst V.hom p) rfl
  let l : U ⟶ Over.mk p := Over.homMk (pullback.snd V.hom p) pullback.condition.symm
  let m := sheet (p := p) (A := U) (l := l.left) (Over.w l)
  have he : m ≫ ((Over.pullback p).map t).left = 𝟙 _ := by
    apply pullback.hom_ext
    · rw [Category.assoc, (RelativeIdentityComponent.overPullback_isPullback p t).w,
        Category.id_comp]
      unfold m
      rw [sheet_fst_assoc]
      rfl
    · rw [Category.assoc, show ((Over.pullback p).map t).left ≫ pullback.snd V.hom p =
        pullback.snd U.hom p from Over.w ((Over.pullback p).map t), Category.id_comp]
      exact sheet_snd _
  have hv (z : V ⟶ J.X) : E.sheetValue m (t ≫ z) = E.points V z := by
    simp only [sheetValue, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, E.natural]
    apply Units.ext
    change (m ≫ ((Over.pullback p).map t).left).appTop (E.points V z).val = (E.points V z).val
    rw [he]
    simp
    rfl
  exact (E.points V).injective ((hv x).symm.trans ((h t l).trans (hv y)))

/-- Test the coordinates of the power on every sheet, including after base change. -/
theorem power_sheet_ext {x y : V ⟶ K.X}
    (h : ∀ {U : Over Y} (t : U ⟶ V) (l : U ⟶ Over.mk p) (i : I),
      E.sheetValue (sheet (p := p) (A := U) (l := l.left) (Over.w l))
        ((t ≫ x) ≫ (CommGroupScheme.groupHom (D.proj i)).hom.hom) =
      E.sheetValue (sheet (p := p) (A := U) (l := l.left) (Over.w l))
        ((t ≫ y) ≫ (CommGroupScheme.groupHom (D.proj i)).hom.hom)) : x = y := by
  have hp (i : I) : x ≫ (CommGroupScheme.groupHom (D.proj i)).hom.hom =
      y ≫ (CommGroupScheme.groupHom (D.proj i)).hom.hom := by
    apply E.sheet_ext
    intro U t l
    simpa only [Category.assoc] using h t l i
  have hd (z : V ⟶ K.X) : z = z ≫ (CommGroupScheme.groupHom (∑ i, D.proj i ≫ D.single i)).hom.hom := by
    rw [D.total, show (CommGroupScheme.groupHom (𝟙 K)).hom.hom = 𝟙 _ from rfl, Category.comp_id]
  rw [hd x, hd y, comp_groupHom_sum, comp_groupHom_sum]
  simp only [comp_groupHom_comp, hp]

/-- On the lift, each coordinate of the sum of translates is the corresponding
basis character of the product norm. -/
theorem sheet_sum_action {l : V.left ⟶ Z} (hl : l ≫ p = V.hom) (y : V ⟶ K.X) (i : I) :
    E.sheetValue (sheet hl) ((y ≫ (CommGroupScheme.groupHom
      (∑ g : G, (E.inducedAction σ D b ρ g).asHom)).hom.hom) ≫
        (CommGroupScheme.groupHom (D.proj i)).hom.hom) =
    E.deckNorm σ hl D b R ρ y (Multiplicative.ofAdd (R.toPerfPair.symm (b.coord i))) := by
  rw [← comp_groupHom_comp, Preadditive.sum_comp, comp_groupHom_sum, map_prod, deckNorm_apply]
  refine Finset.prod_congr rfl fun g _ => ?_
  change E.sheetValue (sheet hl) (y ≫ (CommGroupScheme.groupHom
    (D.matrix b (ρ g) (E.deckAction σ g).asHom ≫ D.proj i)).hom.hom) = _
  rw [PowerCoordinates.matrix, PowerCoordinates.assemble, Preadditive.sum_comp,
    comp_groupHom_sum, map_prod]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [Category.assoc, Category.assoc, D.column_proj, comp_groupHom_comp, comp_groupHom_comp,
    comp_groupHom_zsmul, show (CommGroupScheme.groupHom (𝟙 J)).hom.hom = 𝟙 _ from rfl,
    Category.comp_id, map_zpow, E.sheetValue_deck, LinearEquiv.apply_symm_apply]
  rfl

end Evaluation

variable {B : Scheme.{u}} {X : Over B} {A : Over B} {T C P : Over X.left}
  {rs : C.left.Opens} {π : T ⟶ C} {a : Parameter X C A} {H : GroupScheme X.left}
  {Z : Scheme.{u}} (ν : Z ⟶ (splitCameralCover X P π a).left)
variable {D : Type w} [Group D] {L : Type d} {M : Type u} [AddCommGroup M]
  {N : Type e} [AddCommGroup N] {R : RootDatum L M N} (δ : D →* R.Aut)
variable {G : Type v} [Group G] [Fintype G] {I : Type f} [Fintype I]
  {J K : CommGroupScheme (family X A).left} {J₀ : CommGroupScheme C.left}
  (F : DeckSections P H (weylAction δ)) (α : SchemeAction H T) (hπ : α.IsInvariant π)
  (iG : G →* SemidirectProduct R.weylGroup D (weylAction δ))
  (σ : G →* Aut (Over.mk (ν ≫ (splitCameralCover X P π a).hom)))
  (hσ : ∀ g, (σ g).asIso.hom.left ≫ ν =
    ν ≫ (splitCameralAction X a π F α hπ (iG g)).asIso.hom.left)
  (E : UnitRestriction (ν ≫ (splitCameralCover X P π a).hom) J)
  (U₀ : PowerCoordinates J K I) (b : Module.Basis I ℤ N)
  (T₀ : RegularTorusChart rs π P J₀ M) (hT : T₀.RespectsDeck δ F α hπ)

local notation "p" => ν ≫ Over.hom (splitCameralCover X P π a)

/-- The map from the centralizer to the induced group evaluates in the chart
of each regular lift as the basis characters of the section. -/
def IsChartMap (κ : centralizer X J₀ a ⟶ K) : Prop :=
  ∀ {V : Over (family X A).left} (hr : Set.range V.hom ⊆ (regularOpen X rs a : Set _))
    (l : V ⟶ Over.mk p) (y : V ⟶ (centralizer X J₀ a).X) (i : I),
    E.sheetValue (sheet (A := V) (l := l.left) (Over.w l))
      ((y ≫ (CommGroupScheme.groupHom κ).hom.hom) ≫
        (CommGroupScheme.groupHom (U₀.proj i)).hom.hom) =
    T₀.chart X a V (ofLift ν hr l) y (Multiplicative.ofAdd (R.toPerfPair.symm (b.coord i)))

variable {B' : CommGroupScheme (family X A).left}
  [Etale ((ν ≫ (splitCameralCover X P π a).hom) ∣_ regularOpen X rs a)]
  (ht : DeckTransitive σ (regularOpen X rs a))
  (j : centralizer X J₀ a ⟶ B') (q : K ⟶ B') (inc : B' ⟶ K)

include hσ hT ht in
/-- Testing the centralizer map on the basis characters suffices to compare
the global sum of translates with the framed norm. -/
theorem comparison_of_chartMap [Mono (CommGroupScheme.groupHom inc).hom.hom]
    (hj : E.IsChartMap (R := R) ν U₀ b T₀ (j ≫ inc))
    (hq : q ≫ inc = ∑ g, (E.inducedAction σ U₀ b ((cameralRepresentation δ).comp iG) g).asHom) :
    E.IsNormComparison ν σ U₀ b R ((cameralRepresentation δ).comp iG) T₀ j q := by
  intro V S l hl y
  have hr : Set.range V.hom ⊆ (regularOpen X rs a : Set _) := by
    rintro _ ⟨z, rfl⟩
    exact S.regular ⟨z, rfl⟩
  have hs : S = ofLift ν hr l := by
    obtain ⟨_, ht', hw⟩ := S.splitPoint_spec X a
    cases S
    simp only [ofLift, RegularTorusFrame.mk.injEq]
    simp only [← Category.assoc l.left ν, hl]
    exact ⟨ht'.symm, hw.symm⟩
  rw [hs]
  apply (cancel_mono (CommGroupScheme.groupHom inc).hom.hom).mp
  rw [← comp_groupHom_comp, ← comp_groupHom_comp, hq]
  apply E.power_sheet_ext U₀
  intro W t m i
  have hw : Set.range W.hom ⊆ (regularOpen X rs a : Set _) := by
    rw [← Over.w t]
    rintro _ ⟨z, rfl⟩
    exact hr ⟨t.left z, rfl⟩
  rw [← Category.assoc t y, ← Category.assoc t (E.normAt _ _ _ _ _ _ _ _ _),
    ← normAt_natural, ← ofLift_restrict ν hr l t hw,
    ← E.normAt_eq ν hw (t ≫ l) δ F α hπ iG σ hσ U₀ b T₀ hT ht m,
    hj hw m, E.normAt_chart, E.sheet_sum_action σ U₀ b R ((cameralRepresentation δ).comp iG)]

end Langlands.Ngo.Hitchin.UnitRestriction
