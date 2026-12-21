import Langlands.Ngo.Hitchin.NormDescent

/-! # Comparing the regular norm in a second group model -/

noncomputable section
open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open scoped CategoryTheory.Obj CategoryTheory.MonObj
universe u v w d e f r

namespace Langlands.Ngo.Hitchin

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 900000

open MarkedModification RegularTorusFrame

section Columns
namespace UnitRestriction

variable {G : Type v} [Group G] [Fintype G] {I : Type f} [Fintype I]
  {L : Type d} {M : Type r} [AddCommGroup M] {N : Type e} [AddCommGroup N]
  {Y Z : Scheme.{u}} {p : Z ⟶ Y} {J K : CommGroupScheme Y}
  (E : UnitRestriction p J) (σ : G →* Aut (Over.mk p))
  {V : Over Y} {l : V.left ⟶ Z} (hl : l ≫ p = V.hom)
  (D : PowerCoordinates J K I) (b : Module.Basis I ℤ N) (R : RootDatum L M N)
  (ρ : Representation ℤ G N)

/-- Evaluation of a column of the norm on an arbitrary restricted unit. -/
theorem deckNorm_column (y : V ⟶ J.X) (n : N) (χ : M) :
    E.deckNorm σ hl D b R ρ (y ≫ (CommGroupScheme.groupHom (D.column b n)).hom.hom)
      (Multiplicative.ofAdd χ) =
    ∏ g : G, E.sheetValue (deckSheet σ hl g) y ^ R.toPerfPair χ (ρ g n) := by
  rw [deckNorm_apply]
  refine Finset.prod_congr rfl fun g _ => ?_
  have h : R.toPerfPair χ (ρ g n) = ∑ i, b.repr n i * R.toPerfPair χ (ρ g (b i)) := by
    conv_lhs => rw [← b.sum_repr n]
    simp only [map_sum, map_zsmul, zsmul_eq_mul, Int.cast_id]
  rw [h]
  simp only [← comp_groupHom_comp, D.column_proj, comp_groupHom_zsmul,
    show (CommGroupScheme.groupHom (𝟙 J)).hom.hom = 𝟙 _ from rfl, Category.comp_id,
    map_zpow, ← zpow_mul]
  generalize (Finset.univ : Finset I) = s
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih => rw [Finset.prod_insert hi, Finset.sum_insert hi, ih, zpow_add]

end UnitRestriction
end Columns

variable {B : Scheme.{u}} {X : Over B} {A : Over B} {T C P : Over X.left}
  {rs : C.left.Opens} {π : T ⟶ C} {a : Parameter X C A} {H : GroupScheme X.left}
  {Z : Scheme.{u}} (ν : Z ⟶ (splitCameralCover X P π a).left)
  {G : Type v} [Group G] [Fintype G] {I : Type f} [Fintype I]
  {L : Type d} {N : Type e} [AddCommGroup N]
  {J K B' : CommGroupScheme (family X A).left} {J₀ : CommGroupScheme C.left}
  (σ : G →* Aut (Over.mk (ν ≫ (splitCameralCover X P π a).hom)))
  (E : UnitRestriction (ν ≫ (splitCameralCover X P π a).hom) J)
  (U₀ : PowerCoordinates J K I) (b : Module.Basis I ℤ N)

namespace UnitRestriction

local notation "p" => ν ≫ Over.hom (splitCameralCover X P π a)

section Comparison
variable {M : Type r} [AddCommGroup M] (R : RootDatum L M N)
  (ρ : Representation ℤ G N) (T₀ : RegularTorusChart rs π P J₀ M)
  (j : centralizer X J₀ a ⟶ B') (q : K ⟶ B')

/-- Comparison in a common group model on every regular test with a compatible lift. -/
def IsNormComparison : Prop :=
  ∀ {V : Over (family X A).left} (S : RegularTorusFrame rs π P ((Over.map a.left).obj V))
    (l : V ⟶ Over.mk p), l.left ≫ ν = S.splitPoint X a → ∀ y : V ⟶ K.X,
    y ≫ (CommGroupScheme.groupHom q).hom.hom =
      E.normAt σ U₀ b R ρ T₀ S l y ≫ (CommGroupScheme.groupHom j).hom.hom

variable {ν σ E U₀ b R ρ T₀ j q}

/-- A unit supported on the identity sheet has the same image as the cocharacter transition. -/
theorem IsNormComparison.column (h : E.IsNormComparison ν σ U₀ b R ρ T₀ j q)
    {V : Over (family X A).left} (S : RegularTorusFrame rs π P ((Over.map a.left).obj V))
    (l : V ⟶ Over.mk p) (hl : l.left ≫ ν = S.splitPoint X a)
    (hd : ∀ g, g ≠ 1 → Disjoint (Set.range (deckSheet σ (V := V) (l := l.left) (Over.w l) g))
      (Set.range (deckSheet σ (V := V) (l := l.left) (Over.w l) 1)))
    {u : Γ(V.left, ⊤)ˣ} {y : V ⟶ J.X}
    (hy : ExtendsByOne (deckSheet σ (V := V) (l := l.left) (Over.w l) 1) u (E.points V y)) (n : N) :
    y ≫ (CommGroupScheme.groupHom (U₀.column b n ≫ q)).hom.hom =
      cocharacterTransition R (T₀.chart X a V S) u n ≫ (CommGroupScheme.groupHom j).hom.hom := by
  rw [comp_groupHom_comp, h S l hl]
  apply congrArg (· ≫ (CommGroupScheme.groupHom j).hom.hom)
  apply (cocharacterTransition_eq_iff R _ _ _ _).mpr
  intro χ
  rw [normAt_chart, deckNorm_column, Finset.prod_eq_single 1]
  · have he : E.sheetValue (deckSheet σ (V := V) (l := l.left) (Over.w l) 1) y = u :=
      Units.ext hy.on_image
    rw [he, map_one, Module.End.one_apply]
  · intro g _ hg
    have he : E.sheetValue (deckSheet σ (V := V) (l := l.left) (Over.w l) g) y = 1 :=
      Units.ext (hy.off_image _ (hd g hg))
    rw [he, one_zpow]
  · simp

end Comparison

variable {D : Type w} [Group D] {M : Type u} [AddCommGroup M] {R : RootDatum L M N}
  (δ : D →* R.Aut) (F : DeckSections P H (weylAction δ)) (α : SchemeAction H T)
  (hπ : α.IsInvariant π) (iG : G →* SemidirectProduct R.weylGroup D (weylAction δ))
  (hσ : ∀ g, (σ g).asIso.hom.left ≫ ν =
    ν ≫ (splitCameralAction X a π F α hπ (iG g)).asIso.hom.left)
  (T₀ : RegularTorusChart rs π P J₀ M) (hT : T₀.RespectsDeck δ F α hπ)
  [Etale ((ν ≫ (splitCameralCover X P π a).hom) ∣_ regularOpen X rs a)]
  (ht : DeckTransitive σ (regularOpen X rs a))
  [QuasiCompact (ν ≫ (splitCameralCover X P π a).hom)]
  [Surjective (ν ≫ (splitCameralCover X P π a).hom)]
  (j : centralizer X J₀ a ⟶ B') (q : K ⟶ B')

local notation "O" => regularOpen X rs a

theorem comparison_of_openNorm
    (hq : (GroupScheme.baseChange (O).ι).map (CommGroupScheme.groupHom q) =
      E.openNorm ν δ F α hπ iG σ hσ U₀ b T₀ hT ht ≫
        (GroupScheme.baseChange (O).ι).map (CommGroupScheme.groupHom j)) :
    E.IsNormComparison ν σ U₀ b R ((cameralRepresentation δ).comp iG) T₀ j q := by
  intro V S l hl y
  have hr : Set.range V.hom ⊆ (O : Set _) := by
    rintro _ ⟨z, rfl⟩
    exact S.regular ⟨z, rfl⟩
  have hs : S = ofLift ν hr l := by
    obtain ⟨_, ht', hw⟩ := S.splitPoint_spec X a
    cases S
    simp only [ofLift, RegularTorusFrame.mk.injEq]
    simp only [← Category.assoc l.left ν, hl]
    exact ⟨ht'.symm, hw.symm⟩
  rw [hs]
  obtain ⟨W, ⟨⟩, u⟩ := V
  have he : ∃ f : W ⟶ (O).toScheme, f ≫ (O).ι = u := by
    have h : Set.range u ⊆ Set.range (O).ι := by rw [Scheme.Opens.range_ι]; exact hr
    exact ⟨IsOpenImmersion.lift (O).ι u h, IsOpenImmersion.lift_fac _ _ _⟩
  obtain ⟨f, hf⟩ := he
  subst u
  let t := Over.mk f
  let z := (baseChangePointsEquiv (O).ι K.toGrp t).symm y
  have hz : baseChangePointsEquiv (O).ι K.toGrp t z = y := MulEquiv.apply_symm_apply _ _
  have h : baseChangePointsEquiv (O).ι B'.toGrp t
      (z ≫ ((GroupScheme.baseChange (O).ι).map (CommGroupScheme.groupHom q)).hom.hom) =
      baseChangePointsEquiv (O).ι K.toGrp t z ≫ (CommGroupScheme.groupHom q).hom.hom :=
    (Over.mapPullbackAdj (O).ι).homEquiv_naturality_right_symm _ _
  let m := E.openNorm ν δ F α hπ iG σ hσ U₀ b T₀ hT ht
  have hj : baseChangePointsEquiv (O).ι B'.toGrp t
      ((z ≫ m.hom.hom) ≫ ((GroupScheme.baseChange (O).ι).map (CommGroupScheme.groupHom j)).hom.hom) =
      baseChangePointsEquiv (O).ι (centralizer X J₀ a).toGrp t (z ≫ m.hom.hom) ≫
        (CommGroupScheme.groupHom j).hom.hom :=
    (Over.mapPullbackAdj (O).ι).homEquiv_naturality_right_symm _ _
  rw [hq, hz] at h
  unfold m at hj
  rw [E.openNorm_points ν δ F α hπ iG σ hσ U₀ b T₀ hT ht t l, hz] at hj
  exact h.symm.trans ((congrArg (baseChangePointsEquiv (O).ι B'.toGrp t)
    (Category.assoc z m.hom.hom _).symm).trans hj)

end UnitRestriction
end Langlands.Ngo.Hitchin
