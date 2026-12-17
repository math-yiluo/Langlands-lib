import Langlands.Ngo.ToralTwistTorsor
import Langlands.Ngo.ToralRegularTorsorProof
import Langlands.GroupScheme.SubgroupFunctor.EtaleLocality

/-! # Unique Weyl translation on the twisted regular locus -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite Langlands.GroupScheme
open scoped CategoryTheory.MonObj

namespace Langlands.Ngo

universe u v w z

namespace ToralTwist.Weyl

section Components

variable {S M R : Scheme.{u}} {G : Type v} [Finite G] {T V : Over S}
  {j : G → (R ⟶ M)}

/-- The summands of a finite coproduct still give a coproduct after pullback,
allowing labels in any universe. -/
private theorem pullback_components (H : IsColimit (Cofan.mk M j)) {Y : Scheme.{u}} (p : Y ⟶ M) :
    Nonempty (IsColimit (Cofan.mk Y fun i => pullback.fst p (j i))) := by
  refine ((FinitaryExtensive.isVanKampen_finiteCoproducts H)
    (Cofan.mk Y fun i => pullback.fst p (j i))
    (Discrete.natTrans fun i => pullback.snd p (j i.as)) p ?_
    (NatTrans.Equifibered.of_discrete _)).mpr ?_
  · ext i
    simp [pullback.condition]
  · intro i
    exact IsPullback.of_hasPullback p (j i.as)

private theorem components_ext (H : IsColimit (Cofan.mk M j)) (p : T.left ⟶ M)
    {x y : T ⟶ V} (h : ∀ {U : Over S} (g : U ⟶ T) (i : G) (r : U.left ⟶ R),
      g.left ≫ p = r ≫ j i → g ≫ x = g ≫ y) : x = y := by
  apply Over.OverMorphism.ext
  apply Cofan.IsColimit.hom_ext (pullback_components H p).some
  intro i
  let U := Over.mk (pullback.fst p (j i) ≫ T.hom)
  let g : U ⟶ T := Over.homMk (pullback.fst p (j i)) rfl
  exact congrArg CommaMorphism.left (h g i (pullback.snd p (j i)) pullback.condition)

/-- On the inverse image of the `i`-th component the label is `i`. -/
private theorem exists_label (H : IsColimit (Cofan.mk M j)) (p : T.left ⟶ M) :
    ∃ v : T ⟶ ConstantFinite.space S G, ∀ {U : Over S} (g : U ⟶ T) (i : G) (r : U.left ⟶ R),
      g.left ≫ p = r ≫ j i → g ≫ v = ConstantFinite.point U i := by
  let c := (pullback_components H p).some
  let d := Cofan.IsColimit.desc c fun i =>
    pullback.fst p (j i) ≫ T.hom ≫ ConstantFinite.sectionHom S i
  have hd (i : G) : pullback.fst p (j i) ≫ d =
      pullback.fst p (j i) ≫ T.hom ≫ ConstantFinite.sectionHom S i :=
    Cofan.IsColimit.fac c _ i
  have hw : d ≫ (ConstantFinite.space S G).hom = T.hom := by
    apply Cofan.IsColimit.hom_ext c
    intro i
    change pullback.fst p (j i) ≫ d ≫ _ = pullback.fst p (j i) ≫ T.hom
    rw [← Category.assoc, hd, Category.assoc, Category.assoc, ConstantFinite.sectionHom_hom,
      Category.comp_id]
  refine ⟨Over.homMk d hw, ?_⟩
  intro U g i r h
  apply Over.OverMorphism.ext
  change g.left ≫ d = U.hom ≫ ConstantFinite.sectionHom S i
  have e := congrArg (pullback.lift g.left r h ≫ ·) (hd i)
  rwa [← Category.assoc, pullback.lift_fst, ← Category.assoc, pullback.lift_fst,
    ← Category.assoc, Over.w] at e

end Components

private theorem point_ext {S : Scheme.{u}} {T V : Over S} {G : Type v} [Finite G]
    (v : T ⟶ ConstantFinite.space S G) {x y : T ⟶ V}
    (h : ∀ {U : Over S} (g : U ⟶ T) (i : G), g ≫ v = ConstantFinite.point U i →
      g ≫ x = g ≫ y) : x = y := by
  apply components_ext (ConstantFinite.sectionsColimit S G) v.left
  intro U g i r hr
  apply h g i
  have e : r = U.hom := by
    have e' := Over.w (g ≫ v)
    change (g.left ≫ v.left) ≫ (ConstantFinite.space S G).hom = U.hom at e'
    rwa [hr, Category.assoc, ConstantFinite.sectionHom_hom, Category.comp_id] at e'
  exact Over.OverMorphism.ext (e ▸ hr : g.left ≫ v.left = U.hom ≫ ConstantFinite.sectionHom S i)

private theorem map_fst {S B : Scheme.{u}} {f : S ⟶ B} {T : Over S} {Y Z : Over B}
    (x : T ⟶ (Over.pullback f).obj Y) (q : Y ⟶ Z) :
    (x ≫ (Over.pullback f).map q).left ≫ pullback.fst Z.hom f =
      (x.left ≫ pullback.fst Y.hom f) ≫ q.left := by
  change (x.left ≫ pullback.lift _ _ _) ≫ pullback.fst _ _ = _
  rw [Category.assoc, pullback.lift_fst, Category.assoc]

variable {D : Type v} [Group D] {S : Scheme.{u}} {ρ : EtaleRightTorsor S D}
  {k : Type u} [Field k] {X : Type u} [AddCommGroup X] {I : Type w} {Y : Type z}
  [AddCommGroup Y] {P : RootDatum I X Y} {f : S ⟶ Spec (CommRingCat.of k)}
  {a : D →* P.Aut} [Finite I] {A : ToralTwist f ρ a} (W : A.Weyl) {T : Over S}

attribute [local instance] finite_weylGroup

/-- Pullback on the coordinate algebra is by the inverse Weyl element. -/
private theorem chart_action_iff (s : ρ.F.obj (op T)) (w : P.weylGroup)
    (x y : T ⟶ (Over.pullback f).obj (toralSpace k X)) :
    W.action.act (W.chart s (ConstantFinite.point T w)) (A.space.chart s x) =
      A.space.chart s y ↔
    (x.left ≫ pullback.fst _ _) ≫ toralTranslate k P w = y.left ≫ pullback.fst _ _ := by
  have h : (toralSpaceTransport k P w.val).asIso.hom.left = toralTranslate k P w := rfl
  rw [W.action_chart, (A.space.chart s).injective.eq_iff, ← h, ← map_fst]
  refine ⟨fun e => by rw [e], fun e => ?_⟩
  apply Over.OverMorphism.ext
  apply pullback.hom_ext
  · exact e
  · exact (Over.w _).trans (Over.w y).symm

private theorem graph_iff {Z : Scheme.{u}}
    (p : Z ⟶ pullback (toralRegularCover k P) (toralRegularCover k P)) (w : P.weylGroup) :
    (∃ r, p = r ≫ toralRegularGraph k P w) ↔
    (p ≫ pullback.snd _ _ ≫ (toralRegularSource k P).ι) ≫ toralTranslate k P w =
      p ≫ pullback.fst _ _ ≫ (toralRegularSource k P).ι := by
  constructor
  · rintro ⟨r, rfl⟩
    simp [toralRegularGraph]
  · intro h
    refine ⟨p ≫ pullback.snd _ _, ?_⟩
    apply pullback.hom_ext
    · apply (cancel_mono (toralRegularSource k P).ι).mp
      simpa only [toralRegularGraph, Category.assoc, pullback.lift_fst_assoc,
        toralRegularTranslate_ι] using h.symm
    · simp [toralRegularGraph]

private theorem exists_pair (x y : T.left ⟶ (toralSpace k X).left)
    (hx : (x ≫ (toralCover k P).left) ⁻¹ᵁ toralRegular k P = ⊤)
    (hxy : x ≫ (toralCover k P).left = y ≫ (toralCover k P).left) :
    ∃ p : T.left ⟶ pullback (toralRegularCover k P) (toralRegularCover k P),
      p ≫ pullback.snd _ _ ≫ (toralRegularSource k P).ι = x ∧
      p ≫ pullback.fst _ _ ≫ (toralRegularSource k P).ι = y := by
  have h (z : T.left ⟶ (toralSpace k X).left)
      (hz : (z ≫ (toralCover k P).left) ⁻¹ᵁ toralRegular k P = ⊤) :
      ∃ z', z' ≫ (toralRegularSource k P).ι = z := by
    have hr : Set.range z ⊆ Set.range (toralRegularSource k P).ι := by
      rw [Scheme.Opens.range_ι]
      rintro _ ⟨t, rfl⟩
      change t ∈ (z ≫ (toralCover k P).left) ⁻¹ᵁ toralRegular k P
      rw [hz]
      trivial
    exact ⟨IsOpenImmersion.lift _ _ hr, IsOpenImmersion.lift_fac _ _ hr⟩
  obtain ⟨x', ex⟩ := h x hx
  obtain ⟨y', ey⟩ := h y (hxy ▸ hx)
  have e : y' ≫ toralRegularCover k P = x' ≫ toralRegularCover k P := by
    apply (cancel_mono (toralRegular k P).ι).mp
    rw [Category.assoc, Category.assoc, toralRegularCover, morphismRestrict_ι,
      ← Category.assoc, ← Category.assoc, ey, ex, hxy]
  exact ⟨pullback.lift y' x' e, (pullback.lift_snd_assoc ..).trans ex,
    (pullback.lift_fst_assoc ..).trans ey⟩

/-- In a frame the two lifts define a map to the graph coproduct. Pulling it
back gives the section of the constant group, component by component. -/
private theorem in_frame
    (H : IsColimit (Cofan.mk (pullback (toralRegularCover k P) (toralRegularCover k P))
      (toralRegularGraph k P)))
    (s : ρ.F.obj (op T)) (x y : T ⟶ A.space.bundle)
    (hx : (x ≫ A.cover).left ⁻¹ᵁ A.regular = ⊤) (hxy : x ≫ A.cover = y ≫ A.cover) :
    ∃! w : T ⟶ W.group.X, W.action.act w x = y := by
  obtain ⟨x, rfl⟩ := (A.space.chart s).surjective x
  obtain ⟨y, rfl⟩ := (A.space.chart s).surjective y
  rw [A.cover_chart, A.regular_chart, map_fst] at hx
  rw [A.cover_chart, A.cover_chart, (A.base.chart s).injective.eq_iff] at hxy
  have e := congrArg (fun q => q.left ≫ pullback.fst (toralBase k P).hom f) hxy
  rw [map_fst, map_fst] at e
  obtain ⟨p, ex, ey⟩ := exists_pair (T := T) _ _ hx e
  obtain ⟨v, hv⟩ := exists_label H p
  have criterion {U : Over S} (g : U ⟶ T) (i : P.weylGroup) :
      W.action.act (W.chart (ρ.F.map g.op s) (ConstantFinite.point U i))
          (g ≫ A.space.chart s x) = g ≫ A.space.chart s y ↔
        ∃ r, g.left ≫ p = r ≫ toralRegularGraph k P i := by
    rw [← A.space.naturality, ← A.space.naturality, chart_action_iff, graph_iff,
      Category.assoc g.left p, Category.assoc g.left p, ex, ey]
    simp only [Over.comp_left, Category.assoc]
  refine ⟨W.chart s v, ?_, ?_⟩
  · apply components_ext H p
    intro U g i r h
    rw [SchemeAction.naturality, W.naturality, hv g i r h]
    exact (criterion g i).mpr ⟨r, h⟩
  · intro w hw
    obtain ⟨v', rfl⟩ := (W.chart s).surjective w
    apply congrArg (W.chart s)
    apply point_ext v'
    intro U g i h
    have e' := congrArg (g ≫ ·) hw
    rw [SchemeAction.naturality, W.naturality, h] at e'
    obtain ⟨r, hr⟩ := (criterion g i).mp e'
    exact h.trans (hv g i r hr).symm

/-- Uniqueness on framed tests enforces compatibility even when the two
frames on an overlap differ. -/
private theorem of_frames
    (H : ∀ {U : Over S}, ρ.F.obj (op U) → ∀ x y : U ⟶ A.space.bundle,
      (x ≫ A.cover).left ⁻¹ᵁ A.regular = ⊤ → x ≫ A.cover = y ≫ A.cover →
        ∃! w : U ⟶ W.group.X, W.action.act w x = y) : W.SimplyTransitive := by
  intro T x y hx hxy
  have local_unique {U : Over S} (g : U ⟶ T) (s : ρ.F.obj (op U)) :
      ∃! w : U ⟶ W.group.X, W.action.act w (g ≫ x) = g ≫ y := by
    apply H s
    · rw [Category.assoc]
      exact A.regular_comp hx g
    · rw [Category.assoc, hxy, Category.assoc]
  obtain ⟨𝒰, h𝒰⟩ := ρ.locally_nonempty
  let 𝒱 : Scheme.Cover.{u} (Scheme.precoverage @Etale) T.left := 𝒰.pullback₁ T.hom
  let : EffectiveEpiFamily 𝒱.X 𝒱.f := SubgroupFunctor.effectiveEpiFamily_etaleCover 𝒱
  let V (i : 𝒱.I₀) := Over.mk (𝒱.f i ≫ T.hom)
  let b (i : 𝒱.I₀) : V i ⟶ T := Over.homMk (𝒱.f i) rfl
  let r (i : 𝒱.I₀) : V i ⟶ Over.mk (𝒰.f i) :=
    Over.homMk (𝒰.pullbackHom T.hom i) (𝒰.pullbackHom_map T.hom i)
  let s (i : 𝒱.I₀) : ρ.F.obj (op (V i)) := ρ.F.map (r i).op (h𝒰 i).some
  choose w hw using fun i => (local_unique (b i) (s i)).exists
  have compat {Z : Scheme.{u}} (i j : 𝒱.I₀) (p : Z ⟶ 𝒱.X i) (q : Z ⟶ 𝒱.X j)
      (e : p ≫ 𝒱.f i = q ≫ 𝒱.f j) : p ≫ (w i).left = q ≫ (w j).left := by
    let U := Over.mk (p ≫ 𝒱.f i ≫ T.hom)
    let l : U ⟶ V i := Over.homMk p rfl
    let m : U ⟶ V j := Over.homMk q (by
      change q ≫ 𝒱.f j ≫ T.hom = p ≫ 𝒱.f i ≫ T.hom
      rw [← Category.assoc, ← Category.assoc, e])
    have he : l ≫ b i = m ≫ b j := Over.OverMorphism.ext e
    have he' : l ≫ w i = m ≫ w j := by
      apply (local_unique (l ≫ b i) (ρ.F.map l.op (s i))).unique
      · rw [Category.assoc, Category.assoc, ← SchemeAction.naturality, hw]
      · rw [he, Category.assoc, Category.assoc, ← SchemeAction.naturality, hw]
    exact congrArg CommaMorphism.left he'
  let d := EffectiveEpiFamily.desc 𝒱.X 𝒱.f (fun i => (w i).left) compat
  have hd (i : 𝒱.I₀) : 𝒱.f i ≫ d = (w i).left := EffectiveEpiFamily.fac _ _ _ compat i
  have over_S : d ≫ W.group.X.hom = T.hom := by
    apply EffectiveEpiFamily.hom_ext 𝒱.X 𝒱.f
    intro i
    rw [← Category.assoc, hd]
    exact Over.w (w i)
  let t : T ⟶ W.group.X := Over.homMk d over_S
  have ht (i : 𝒱.I₀) : b i ≫ t = w i := Over.OverMorphism.ext (hd i)
  have restrict_ext {B : Over S} {a a' : T ⟶ B} (h : ∀ i, b i ≫ a = b i ≫ a') : a = a' := by
    apply Over.OverMorphism.ext
    apply EffectiveEpiFamily.hom_ext 𝒱.X 𝒱.f
    exact fun i => congrArg CommaMorphism.left (h i)
  refine ⟨t, ?_, ?_⟩
  · apply restrict_ext
    intro i
    rw [SchemeAction.naturality, ht, hw]
  · intro z hz
    apply restrict_ext
    intro i
    rw [ht]
    apply (local_unique (b i) (s i)).unique _ (hw i)
    rw [← SchemeAction.naturality, hz]

/-- The graph coproduct on the split regular locus implies simple transitivity
for any twisted Weyl action satisfying the frame identities. -/
theorem simplyTransitive_of_graph
    (H : IsColimit (Cofan.mk (pullback (toralRegularCover k P) (toralRegularCover k P))
      (toralRegularGraph k P))) : W.SimplyTransitive :=
  W.of_frames fun s => W.in_frame H s

end ToralTwist.Weyl

/-- Over the regular open each pair of lifts differs by a unique twisted Weyl section. -/
theorem toralTwistTorsor : ToralTwistTorsorStatement.{u,v,w,z} := by
  intro k _ X _ _ _ I _ Y _ _ _ P _ b hk S f D _ ρ a A W
  exact W.simplyTransitive_of_graph (toralRegularTorsorGraph k I X Y P b hk).2.2.2.2.some

end Langlands.Ngo
