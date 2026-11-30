import Langlands.GroupScheme.Descent.AffineLimitIsomorphism
import Langlands.GroupScheme.Descent.PullHomCoherence
import Langlands.GroupScheme.Descent.DatumRelation

/-! # Group homomorphisms between pullbacks descend along cofiltered affine limits -/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open CategoryTheory.MonoidalCategory
open scoped CategoryTheory.MonObj CategoryTheory.Obj

attribute [local instance] CategoryTheory.Over.cartesianMonoidalCategory
  CategoryTheory.Over.braidedCategory

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1000000

namespace Langlands.GroupScheme.Descent.LimitSpreading

section Core

variable {B T U : Scheme.{u}} {G H K : GroupScheme B}

/-- The projection to `H` of a homomorphism between two pullbacks of groups over `B`. -/
def core {τ₁ τ₂ : T ⟶ B} (a : (baseChange τ₁).obj G ⟶ (baseChange τ₂).obj H) :
    pullback G.X.hom τ₁ ⟶ H.X.left :=
  a.hom.hom.left ≫ pullback.fst H.X.hom τ₂

theorem core_w {τ₁ τ₂ : T ⟶ B} (a : (baseChange τ₁).obj G ⟶ (baseChange τ₂).obj H) :
    core a ≫ H.X.hom = pullback.snd G.X.hom τ₁ ≫ τ₂ := by
  have hw : a.hom.hom.left ≫ pullback.snd H.X.hom τ₂ = pullback.snd G.X.hom τ₁ :=
    Over.w a.hom.hom
  rw [core, Category.assoc, pullback.condition, reassoc_of% hw]

theorem left_eq_lift {τ₁ τ₂ : T ⟶ B} (a : (baseChange τ₁).obj G ⟶ (baseChange τ₂).obj H) :
    a.hom.hom.left = pullback.lift (core a) (pullback.snd G.X.hom τ₁) (core_w a) := by
  apply pullback.hom_ext
  · simp [core]
  · simpa using (Over.w a.hom.hom)

/-- A homomorphism between pullbacks is determined by its projection. -/
theorem core_injective {τ₁ τ₂ : T ⟶ B}
    {a b : (baseChange τ₁).obj G ⟶ (baseChange τ₂).obj H} (h : core a = core b) : a = b := by
  apply Grp.hom_ext
  apply Over.OverMorphism.ext
  rw [left_eq_lift a, left_eq_lift b]
  simp only [h]

@[simp] theorem core_id (τ : T ⟶ B) :
    core (𝟙 ((baseChange τ).obj G)) = pullback.fst G.X.hom τ := by
  simp [core]

theorem core_comp {τ₁ τ₂ τ₃ : T ⟶ B}
    (a : (baseChange τ₁).obj G ⟶ (baseChange τ₂).obj H)
    (b : (baseChange τ₂).obj H ⟶ (baseChange τ₃).obj K) :
    core (a ≫ b) = pullback.lift (core a) (pullback.snd G.X.hom τ₁) (core_w a) ≫ core b := by
  change (a.hom.hom.left ≫ b.hom.hom.left) ≫ _ = _
  rw [left_eq_lift a, Category.assoc]
  rfl

theorem core_pullHom (q : U ⟶ T) {f g : T ⟶ B} {r s : U ⟶ B}
    (hf : q ≫ f = r) (hg : q ≫ g = s)
    (a : (baseChange f).obj G ⟶ (baseChange g).obj H) :
    core (pullHom q hf hg a) =
      pullback.lift (pullback.fst G.X.hom r) (pullback.snd G.X.hom r ≫ q)
        (by rw [pullback.condition, Category.assoc, hf]) ≫ core a := by
  have h := pullHom_eval q hf hg a (pullback.fst G.X.hom r) (pullback.snd G.X.hom r)
    pullback.condition
  rw [pullback.lift_fst_snd, Category.id_comp] at h
  exact h

/-- Pulling back along equal maps gives the same homomorphism. -/
theorem pullHom_congr {q q' : U ⟶ T} (hq : q = q') {f g : T ⟶ B} {r s : U ⟶ B}
    (hf : q ≫ f = r) (hg : q ≫ g = s) (hf' : q' ≫ f = r) (hg' : q' ≫ g = s)
    (a : (baseChange f).obj G ⟶ (baseChange g).obj H) :
    pullHom q hf hg a = pullHom q' hf' hg' a := by
  subst hq
  rfl

/-- The inverse comparison followed by the first projection is the canonical map of
pullbacks. -/
theorem pullbackComparison_inv_fst_eq_lift (q : U ⟶ T) (f : T ⟶ B) (r : U ⟶ B)
    (h : q ≫ f = r) (G : GroupScheme B) :
    (pullbackComparison f q r h G).inv.hom.hom.left ≫
        pullback.fst (pullback.snd G.X.hom f) q =
      pullback.lift (pullback.fst G.X.hom r) (pullback.snd G.X.hom r ≫ q)
        (by rw [pullback.condition, Category.assoc, h]) := by
  apply pullback.hom_ext
  · rw [pullback.lift_fst, Category.assoc]
    exact pullbackComparison_inv_fst f q r h G
  · have hw : (pullbackComparison f q r h G).inv.hom.hom.left ≫
        pullback.snd (pullback.snd G.X.hom f) q = pullback.snd G.X.hom r :=
      Over.w (pullbackComparison f q r h G).inv.hom.hom
    rw [pullback.lift_snd, Category.assoc, pullback.condition, reassoc_of% hw]

/-- The comparison followed by the canonical map of pullbacks is the first projection. -/
theorem pullbackComparison_hom_lift (q : U ⟶ T) (f : T ⟶ B) (r : U ⟶ B)
    (h : q ≫ f = r) (G : GroupScheme B) :
    (pullbackComparison f q r h G).hom.hom.hom.left ≫
        pullback.lift (pullback.fst G.X.hom r) (pullback.snd G.X.hom r ≫ q)
          (by rw [pullback.condition, Category.assoc, h]) =
      pullback.fst (pullback.snd G.X.hom f) q := by
  rw [← pullbackComparison_inv_fst_eq_lift, ← Category.assoc]
  change ((pullbackComparison f q r h G).hom ≫
    (pullbackComparison f q r h G).inv).hom.hom.left ≫ _ = _
  simp

/-- The homomorphism between direct pullbacks given by the pullback of a map of the
underlying schemes over a level, when that pullback respects the group structures. -/
def comparisonHom (q : U ⟶ T) {f g : T ⟶ B} {r s : U ⟶ B}
    (hf : q ≫ f = r) (hg : q ≫ g = s)
    (m : ((baseChange f).obj G).X ⟶ ((baseChange g).obj H).X)
    [IsMonHom ((Over.pullback q).map m)] :
    (baseChange r).obj G ⟶ (baseChange s).obj H :=
  (pullbackComparison f q r hf G).inv ≫
    (Grp.homMk ((Over.pullback q).map m) :
      (baseChange q).obj ((baseChange f).obj G) ⟶ (baseChange q).obj ((baseChange g).obj H)) ≫
    (pullbackComparison g q s hg H).hom

/-- The projection of `comparisonHom`. -/
theorem core_comparisonHom (q : U ⟶ T) {f g : T ⟶ B} {r s : U ⟶ B}
    (hf : q ≫ f = r) (hg : q ≫ g = s)
    (m : ((baseChange f).obj G).X ⟶ ((baseChange g).obj H).X)
    [IsMonHom ((Over.pullback q).map m)] :
    core (comparisonHom q hf hg m) =
      pullback.lift (pullback.fst G.X.hom r) (pullback.snd G.X.hom r ≫ q)
          (by rw [pullback.condition, Category.assoc, hf]) ≫
        m.left ≫ pullback.fst H.X.hom g := by
  rw [← pullbackComparison_inv_fst_eq_lift q f r hf G]
  change (pullbackComparison f q r hf G).inv.hom.hom.left ≫
      ((Over.pullback q).map m).left ≫ (pullbackComparison g q s hg H).hom.hom.hom.left ≫
        pullback.fst H.X.hom s = _
  rw [pullbackComparison_hom_fst]
  simp only [Over.pullback_map_left, pullback.lift_fst_assoc, Category.assoc]
  rfl

/-- A map at a level whose projection matches a homomorphism at the pullback is, after
pulling back, that homomorphism up to the comparisons. -/
theorem pullback_map_eq_of_core (q : U ⟶ T) {f g : T ⟶ B} {r s : U ⟶ B}
    (hf : q ≫ f = r) (hg : q ≫ g = s)
    (m : ((baseChange f).obj G).X ⟶ ((baseChange g).obj H).X)
    (e : (baseChange r).obj G ⟶ (baseChange s).obj H)
    (h : pullback.lift (pullback.fst G.X.hom r) (pullback.snd G.X.hom r ≫ q)
        (by rw [pullback.condition, Category.assoc, hf]) ≫ m.left ≫
          pullback.fst H.X.hom g = core e) :
    (Over.pullback q).map m =
      ((pullbackComparison f q r hf G).hom ≫ e ≫
        (pullbackComparison g q s hg H).inv).hom.hom := by
  have h' : (Over.pullback q).map m ≫ (pullbackComparison g q s hg H).hom.hom.hom =
      ((pullbackComparison f q r hf G).hom ≫ e).hom.hom := by
    apply Over.OverMorphism.ext
    apply pullback.hom_ext
    · change (((Over.pullback q).map m).left ≫
          (pullbackComparison g q s hg H).hom.hom.hom.left) ≫ pullback.fst H.X.hom s =
        (pullbackComparison f q r hf G).hom.hom.hom.left ≫ core e
      rw [Category.assoc, pullbackComparison_hom_fst, ← h, ← Category.assoc
        (pullbackComparison f q r hf G).hom.hom.hom.left, pullbackComparison_hom_lift]
      simp only [Over.pullback_map_left, pullback.lift_fst_assoc]
      rfl
    · exact (((Over.pullback q).map m) ≫ (pullbackComparison g q s hg H).hom.hom.hom).w.trans
        ((pullbackComparison f q r hf G).hom ≫ e).hom.hom.w.symm
  apply (cancel_mono (pullbackComparison g q s hg H).hom.hom.hom).mp
  rw [h']
  change ((pullbackComparison f q r hf G).hom ≫ e).hom.hom =
    ((pullbackComparison f q r hf G).hom ≫ e ≫ (pullbackComparison g q s hg H).inv ≫
      (pullbackComparison g q s hg H).hom).hom.hom
  simp

end Core

/-- The map of pullbacks induced by a map of the second factors is a base change of it. -/
theorem isPullback_pullbackMap {B X Y Z : Scheme.{u}} (g : Z ⟶ B) (u : X ⟶ Y)
    (τY : Y ⟶ B) (τX : X ⟶ B) (h : u ≫ τY = τX) :
    IsPullback (pullback.map g τX g τY (𝟙 _) u (𝟙 _) (by simp) (by simp [h]))
      (pullback.snd g τX) (pullback.snd g τY) u := by
  have s : IsPullback (pullback.map g τX g τY (𝟙 _) u (𝟙 _) (by simp) (by simp [h]) ≫
      pullback.fst g τY) (pullback.snd g τX) g (u ≫ τY) := by
    have e₁ : pullback.map g τX g τY (𝟙 _) u (𝟙 _) (by simp) (by simp [h]) ≫
        pullback.fst g τY = pullback.fst g τX := by simp
    rw [e₁, h]
    exact IsPullback.of_hasPullback g τX
  exact IsPullback.of_right s (by simp) (IsPullback.of_hasPullback g τY)

section MonHom

/-- The homomorphism equations for a fixed map with quasi-compact source descend from an
affine limit. -/
theorem exists_level_isMonHom_of_quasiCompact {I : Type u} [Category.{u} I] [IsCofiltered I]
    (D : I ⥤ Scheme.{u}) {S : Scheme.{u}} [∀ i, IsAffine (D.obj i)]
    (t : D ⟶ (Functor.const I).obj S) (c : Cone D) (hc : IsLimit c) (p : c.pt ⟶ S)
    (hp : ∀ i, c.π.app i ≫ t.app i = p)
    {G H : GroupScheme S} [QuasiCompact G.X.hom] [LocallyOfFiniteType H.X.hom]
    (f : G.X ⟶ H.X) [IsMonHom ((Over.pullback p).map f)] :
    ∃ i : I, ∀ (j : I) (_ : j ⟶ i), IsMonHom ((Over.pullback (t.app j)).map f) := by
  let F := Over.pullback p
  have h₀ : F.map (η[G.X] ≫ f) = F.map η[H.X] := by
    apply (cancel_epi (Functor.LaxMonoidal.ε F)).mp
    rw [F.map_comp, ← Category.assoc]
    exact IsMonHom.one_hom (F.map f)
  have h₂ : F.map (μ[G.X] ≫ f) = F.map ((f ⊗ₘ f) ≫ μ[H.X]) := by
    apply (cancel_epi (Functor.LaxMonoidal.μ F G.X G.X)).mp
    rw [F.map_comp, F.map_comp, ← Category.assoc,
      ← Functor.LaxMonoidal.μ_natural_assoc]
    exact IsMonHom.mul_hom (F.map f)
  have : QuasiCompact (𝟙_ (Over S)).hom := by
    change QuasiCompact (𝟙 S)
    infer_instance
  have : QuasiCompact (G.X ⊗ G.X).hom := by
    change QuasiCompact (pullback.fst G.X.hom G.X.hom ≫ G.X.hom)
    infer_instance
  obtain ⟨i₀, h₀⟩ := AffineLimit.exists_level_map_eq_of_quasiCompact D t c hc p hp
    (η[G.X] ≫ f) η[H.X] h₀
  obtain ⟨i₂, h₂⟩ := AffineLimit.exists_level_map_eq_of_quasiCompact D t c hc p hp
    (μ[G.X] ≫ f) ((f ⊗ₘ f) ≫ μ[H.X]) h₂
  obtain ⟨i, r₀, r₂, -⟩ := IsCofilteredOrEmpty.cone_objs i₀ i₂
  refine ⟨i, fun j s => ?_⟩
  let Fⱼ := Over.pullback (t.app j)
  constructor
  · have he := h₀ j (s ≫ r₀)
    change (Functor.LaxMonoidal.ε Fⱼ ≫ Fⱼ.map η[G.X]) ≫ Fⱼ.map f =
      Functor.LaxMonoidal.ε Fⱼ ≫ Fⱼ.map η[H.X]
    rw [Category.assoc, ← Fⱼ.map_comp, he]
  · have he := h₂ j (s ≫ r₂)
    change (Functor.LaxMonoidal.μ Fⱼ G.X G.X ≫ Fⱼ.map μ[G.X]) ≫ Fⱼ.map f =
      (Fⱼ.map f ⊗ₘ Fⱼ.map f) ≫
        (Functor.LaxMonoidal.μ Fⱼ H.X H.X ≫ Fⱼ.map μ[H.X])
    rw [Category.assoc, ← Fⱼ.map_comp, he, Fⱼ.map_comp,
      Functor.LaxMonoidal.μ_natural_assoc]

end MonHom

section Limit

variable {I : Type u} [Category.{u} I] (D : I ⥤ Scheme.{u}) {B : Scheme.{u}}

theorem app_naturality (τ : D ⟶ (Functor.const I).obj B) {i j : I} (f : j ⟶ i) :
    D.map f ≫ τ.app i = τ.app j := by
  simp

variable (τ : D ⟶ (Functor.const I).obj B) (G : GroupScheme B)

/-- The pullbacks of a fixed group along the levels of a diagram. -/
@[simps]
def sourceDiagram : I ⥤ Scheme.{u} where
  obj i := pullback G.X.hom (τ.app i)
  map f := pullback.map G.X.hom (τ.app _) G.X.hom (τ.app _) (𝟙 _) (D.map f) (𝟙 _)
    (by simp) (by simp [app_naturality D τ f])
  map_id i := by
    apply pullback.hom_ext <;> simp
  map_comp f g := by
    apply pullback.hom_ext <;> simp

/-- The projection of the source diagram to the diagram of bases. -/
@[simps]
def sourceProjection : sourceDiagram D τ G ⟶ D where
  app i := pullback.snd G.X.hom (τ.app i)
  naturality _ _ f := by simp

variable (c : Cone D) (σ : c.pt ⟶ B) (hσ : ∀ i, c.π.app i ≫ τ.app i = σ)

/-- The pullback of the group to the limit, as a cone over the source diagram. -/
@[simps]
def sourceCone : Cone (sourceDiagram D τ G) where
  pt := pullback G.X.hom σ
  π :=
    { app i := pullback.map G.X.hom σ G.X.hom (τ.app i) (𝟙 _) (c.π.app i) (𝟙 _)
        (by simp) (by simp [hσ i])
      naturality _ _ f := by
        apply pullback.hom_ext
        · simp
        · simp }

/-- The pullback of a limit of affine schemes is a limit. -/
def sourceConeIsLimit [IsConnected I] (hc : IsLimit c) :
    IsLimit (sourceCone D τ G c σ hσ) :=
  isLimitOfIsPullbackOfIsConnected (sourceProjection D τ G) (sourceCone D τ G c σ hσ) c
    { hom := pullback.snd G.X.hom σ
      w i := by simp }
    (fun i => isPullback_pullbackMap G.X.hom (c.π.app i) (τ.app i) σ (hσ i)) hc

theorem sourceCone_π_eq_lift (i : I) :
    (sourceCone D τ G c σ hσ).π.app i =
      pullback.lift (pullback.fst G.X.hom σ) (pullback.snd G.X.hom σ ≫ c.π.app i)
        (by rw [pullback.condition, Category.assoc, hσ i]) := by
  apply pullback.hom_ext <;> simp

theorem sourceDiagram_map_eq_lift {i j : I} (f : j ⟶ i) :
    (sourceDiagram D τ G).map f =
      pullback.lift (pullback.fst G.X.hom (τ.app j))
        (pullback.snd G.X.hom (τ.app j) ≫ D.map f)
        (by rw [pullback.condition, Category.assoc, app_naturality D τ f]) := by
  apply pullback.hom_ext <;> simp

instance [∀ i, IsAffine (D.obj i)] [QuasiCompact G.X.hom] (i : I) :
    CompactSpace ((sourceDiagram D τ G).obj i) := by
  change CompactSpace ((pullback G.X.hom (τ.app i) : Scheme.{u}) : Type u)
  exact QuasiCompact.compactSpace_of_compactSpace (pullback.snd G.X.hom (τ.app i))

instance [∀ i, IsAffine (D.obj i)] [QuasiSeparated G.X.hom] (i : I) :
    QuasiSeparatedSpace ((sourceDiagram D τ G).obj i) := by
  change QuasiSeparatedSpace ((pullback G.X.hom (τ.app i) : Scheme.{u}) : Type u)
  exact quasiSeparatedSpace_of_quasiSeparated (pullback.snd G.X.hom (τ.app i))

instance [∀ i, IsAffine (D.obj i)] {i j : I} (f : i ⟶ j) :
    IsAffineHom ((sourceDiagram D τ G).map f) :=
  MorphismProperty.of_isPullback (P := @IsAffineHom)
    (isPullback_pullbackMap G.X.hom (D.map f) (τ.app j) (τ.app i)
      (app_naturality D τ f)).flip inferInstance

end Limit

section LevelPullback

variable {I : Type u} [Category.{u} I] {D₀ D₁ D₂ : I ⥤ Scheme.{u}}
  (α : D₁ ⟶ D₀) (β : D₂ ⟶ D₀)

/-- The levelwise pullback of two diagrams over a third. -/
@[simps]
def levelPullback : I ⥤ Scheme.{u} where
  obj i := pullback (α.app i) (β.app i)
  map f := pullback.map (α.app _) (β.app _) (α.app _) (β.app _) (D₁.map f) (D₂.map f)
    (D₀.map f) (α.naturality f).symm (β.naturality f).symm
  map_id i := by
    apply pullback.hom_ext <;> simp
  map_comp f g := by
    apply pullback.hom_ext <;> simp

/-- The first projection of the levelwise pullback. -/
@[simps]
def levelPullbackFst : levelPullback α β ⟶ D₁ where
  app i := pullback.fst (α.app i) (β.app i)
  naturality _ _ f := by simp

/-- The second projection of the levelwise pullback. -/
@[simps]
def levelPullbackSnd : levelPullback α β ⟶ D₂ where
  app i := pullback.snd (α.app i) (β.app i)
  naturality _ _ f := by simp

variable {c₀ : Cone D₀} {c₁ : Cone D₁} {c₂ : Cone D₂}
  (a : c₁.pt ⟶ c₀.pt) (b : c₂.pt ⟶ c₀.pt)
  (ha : ∀ i, c₁.π.app i ≫ α.app i = a ≫ c₀.π.app i)
  (hb : ∀ i, c₂.π.app i ≫ β.app i = b ≫ c₀.π.app i)

/-- The pullback of the cone points, as a cone over the levelwise pullback. -/
@[simps]
def levelPullbackCone : Cone (levelPullback α β) where
  pt := pullback a b
  π :=
    { app i := pullback.map a b (α.app i) (β.app i) (c₁.π.app i) (c₂.π.app i) (c₀.π.app i)
        (ha i).symm (hb i).symm
      naturality _ _ f := by
        apply pullback.hom_ext <;> simp }

/-- Levelwise pullbacks of limit cones are limit cones. -/
def levelPullbackConeIsLimit (hc₀ : IsLimit c₀) (hc₁ : IsLimit c₁) (hc₂ : IsLimit c₂) :
    IsLimit (levelPullbackCone α β a b ha hb) where
  lift s := pullback.lift
    (hc₁.lift ⟨s.pt, s.π ≫ levelPullbackFst α β⟩)
    (hc₂.lift ⟨s.pt, s.π ≫ levelPullbackSnd α β⟩)
    (hc₀.hom_ext fun i => by
      rw [Category.assoc, Category.assoc, ← ha i, ← hb i, hc₁.fac_assoc, hc₂.fac_assoc]
      simp [pullback.condition])
  fac s i := by
    apply pullback.hom_ext
    · simp only [levelPullbackCone_π_app, Category.assoc, limit.lift_π, PullbackCone.mk_pt,
        PullbackCone.mk_π_app, pullback.lift_fst_assoc]
      rw [hc₁.fac]
      simp
    · simp only [levelPullbackCone_π_app, Category.assoc, limit.lift_π, PullbackCone.mk_pt,
        PullbackCone.mk_π_app, pullback.lift_snd_assoc]
      rw [hc₂.fac]
      simp
  uniq s m hm := by
    apply pullback.hom_ext
    · rw [pullback.lift_fst]
      apply hc₁.hom_ext
      intro i
      rw [hc₁.fac]
      have h := congrArg (· ≫ pullback.fst (α.app i) (β.app i)) (hm i)
      simpa using h
    · rw [pullback.lift_snd]
      apply hc₂.hom_ext
      intro i
      rw [hc₂.fac]
      have h := congrArg (· ≫ pullback.snd (α.app i) (β.app i)) (hm i)
      simpa using h

end LevelPullback

section Spreading

variable {I : Type u} [Category.{u} I] [IsCofiltered I] (D : I ⥤ Scheme.{u}) {B : Scheme.{u}}
  [∀ i, IsAffine (D.obj i)]
  (τ₁ τ₂ : D ⟶ (Functor.const I).obj B) (c : Cone D) (hc : IsLimit c)
  (σ₁ σ₂ : c.pt ⟶ B) (hσ₁ : ∀ i, c.π.app i ≫ τ₁.app i = σ₁)
  (hσ₂ : ∀ i, c.π.app i ≫ τ₂.app i = σ₂)
  (G H : GroupScheme B)

attribute [local instance] IsCofiltered.isConnected

omit [IsCofiltered I] [∀ i, IsAffine (D.obj i)] in
include hσ₁ hσ₂ in
/-- Pulling a homomorphism back to a later level does not change its pullback to the limit. -/
theorem pullHom_cone_map {i j : I} (f : j ⟶ i)
    (a : (baseChange (τ₁.app i)).obj G ⟶ (baseChange (τ₂.app i)).obj H) :
    pullHom (c.π.app j) (hσ₁ j) (hσ₂ j)
        (pullHom (D.map f) (app_naturality D τ₁ f) (app_naturality D τ₂ f) a) =
      pullHom (c.π.app i) (hσ₁ i) (hσ₂ i) a := by
  rw [pullHom_pullHom]
  exact pullHom_congr (c.w f) _ _ _ _ a

include hc in
/-- Two homomorphisms between pullbacks to a level that agree at the limit agree at a
later level. -/
theorem exists_level_eq [QuasiCompact G.X.hom] [LocallyOfFiniteType H.X.hom] {i : I}
    (a b : (baseChange (τ₁.app i)).obj G ⟶ (baseChange (τ₂.app i)).obj H)
    (h : pullHom (c.π.app i) (hσ₁ i) (hσ₂ i) a = pullHom (c.π.app i) (hσ₁ i) (hσ₂ i) b) :
    ∃ (j : I) (f : j ⟶ i),
      pullHom (D.map f) (app_naturality D τ₁ f) (app_naturality D τ₂ f) a =
        pullHom (D.map f) (app_naturality D τ₁ f) (app_naturality D τ₂ f) b := by
  let t : sourceDiagram D τ₁ G ⟶ (Functor.const I).obj B := sourceProjection D τ₁ G ≫ τ₂
  have hc' := congrArg core h
  rw [core_pullHom, core_pullHom, ← sourceCone_π_eq_lift D τ₁ G c σ₁ hσ₁] at hc'
  obtain ⟨j, f, hf⟩ := Scheme.exists_hom_comp_eq_comp_of_locallyOfFiniteType
    (sourceDiagram D τ₁ G) t H.X.hom (sourceCone D τ₁ G c σ₁ hσ₁)
    (sourceConeIsLimit D τ₁ G c σ₁ hσ₁ hc) (core a) (core b)
    (core_w a).symm (core_w b).symm hc'
  refine ⟨j, f, core_injective ?_⟩
  rw [core_pullHom, core_pullHom, ← sourceDiagram_map_eq_lift]
  exact hf

omit [IsCofiltered I] [∀ i, IsAffine (D.obj i)] in
/-- A homomorphism at a level whose projection factors through a lift of the projection of
a homomorphism at the limit pulls back to that homomorphism. -/
theorem pullHom_eq_of_core {i j : I} (f : j ⟶ i)
    (g : (sourceDiagram D τ₁ G).obj i ⟶ H.X.left)
    (e : (baseChange σ₁).obj G ⟶ (baseChange σ₂).obj H)
    (hg : (sourceCone D τ₁ G c σ₁ hσ₁).π.app i ≫ g = core e)
    (a : (baseChange (τ₁.app j)).obj G ⟶ (baseChange (τ₂.app j)).obj H)
    (ha : core a = (sourceDiagram D τ₁ G).map f ≫ g) :
    pullHom (c.π.app j) (hσ₁ j) (hσ₂ j) a = e := by
  apply core_injective
  rw [core_pullHom, ha, ← sourceCone_π_eq_lift D τ₁ G c σ₁ hσ₁, ← Category.assoc,
    (sourceCone D τ₁ G c σ₁ hσ₁).w f, hg]

include hc in
/-- A homomorphism between pullbacks to a cofiltered limit of affine schemes is the
pullback of a homomorphism at some level. -/
theorem exists_level_lift [QuasiCompact G.X.hom] [QuasiSeparated G.X.hom]
    [LocallyOfFinitePresentation H.X.hom]
    (e : (baseChange σ₁).obj G ⟶ (baseChange σ₂).obj H) :
    ∃ (i : I) (a : (baseChange (τ₁.app i)).obj G ⟶ (baseChange (τ₂.app i)).obj H),
      pullHom (c.π.app i) (hσ₁ i) (hσ₂ i) a = e := by
  let E := sourceDiagram D τ₁ G
  let cE := sourceCone D τ₁ G c σ₁ hσ₁
  let t : E ⟶ (Functor.const I).obj B := sourceProjection D τ₁ G ≫ τ₂
  obtain ⟨i, g, hg, hgb⟩ := Scheme.exists_π_app_comp_eq_of_locallyOfFinitePresentation
    E t H.X.hom cE (sourceConeIsLimit D τ₁ G c σ₁ hσ₁ hc) (core e) (by
      ext j
      simp [t, cE, E, hσ₂, core_w e])
  have hgb' : g ≫ H.X.hom = pullback.snd G.X.hom (τ₁.app i) ≫ τ₂.app i := hgb
  let m : ((baseChange (τ₁.app i)).obj G).X ⟶ ((baseChange (τ₂.app i)).obj H).X :=
    Over.homMk (pullback.lift g (pullback.snd G.X.hom (τ₁.app i)) hgb')
      (pullback.lift_snd _ _ _)
  have hm : m.left ≫ pullback.fst H.X.hom (τ₂.app i) = g := pullback.lift_fst _ _ _
  let q := c.π.app i
  have hmap := pullback_map_eq_of_core q (hσ₁ i) (hσ₂ i) m e (by
    rw [hm, ← sourceCone_π_eq_lift D τ₁ G c σ₁ hσ₁]
    exact hg)
  have : IsMonHom ((Over.pullback q).map m) := by
    rw [hmap]
    infer_instance
  let Dᵢ := Over.forget i ⋙ D
  let tᵢ : Dᵢ ⟶ (Functor.const (Over i)).obj (D.obj i) :=
    { app j := D.map j.hom
      naturality := by
        intro j k r
        change D.map r.left ≫ D.map k.hom = D.map j.hom ≫ 𝟙 _
        rw [← D.map_comp, r.w, Category.comp_id] }
  have : ∀ j : Over i, IsAffine (Dᵢ.obj j) := fun j =>
    inferInstanceAs (IsAffine (D.obj j.left))
  let cᵢ := c.whisker (Over.forget i)
  have hcᵢ : IsLimit cᵢ := (Functor.Initial.isLimitWhiskerEquiv _ c).symm hc
  have hpᵢ : ∀ j, cᵢ.π.app j ≫ tᵢ.app j = q := fun j => c.w j.hom
  have : QuasiCompact ((baseChange (τ₁.app i)).obj G).X.hom := by
    change QuasiCompact (pullback.snd G.X.hom (τ₁.app i))
    infer_instance
  have : LocallyOfFiniteType ((baseChange (τ₂.app i)).obj H).X.hom := by
    change LocallyOfFiniteType (pullback.snd H.X.hom (τ₂.app i))
    infer_instance
  obtain ⟨l, hl⟩ := exists_level_isMonHom_of_quasiCompact Dᵢ tᵢ cᵢ hcᵢ q hpᵢ m
  have : IsMonHom ((Over.pullback (D.map l.hom)).map m) := hl l (𝟙 l)
  refine ⟨l.left, comparisonHom (D.map l.hom) (app_naturality D τ₁ l.hom)
    (app_naturality D τ₂ l.hom) m, ?_⟩
  refine pullHom_eq_of_core D τ₁ τ₂ c σ₁ σ₂ hσ₁ hσ₂ G H l.hom g e hg _ ?_
  rw [core_comparisonHom, hm, sourceDiagram_map_eq_lift]

omit [IsCofiltered I] [∀ i, IsAffine (D.obj i)] in
/-- Pulling back along two successive transition maps is pulling back along their
composite. -/
theorem pullHom_map_comp {i j k : I} (r : k ⟶ j) (g : j ⟶ i)
    (a : (baseChange (τ₁.app i)).obj G ⟶ (baseChange (τ₂.app i)).obj H) :
    pullHom (D.map r) (app_naturality D τ₁ r) (app_naturality D τ₂ r)
        (pullHom (D.map g) (app_naturality D τ₁ g) (app_naturality D τ₂ g) a) =
      pullHom (D.map (r ≫ g)) (app_naturality D τ₁ (r ≫ g))
        (app_naturality D τ₂ (r ≫ g)) a := by
  rw [pullHom_pullHom]
  exact pullHom_congr (D.map_comp r g).symm _ _ _ _ a

omit [IsCofiltered I] [∀ i, IsAffine (D.obj i)] in
/-- Equality of pullbacks to a level persists at every later level. -/
theorem pullHom_map_eq_of_eq {i j k : I} (g : j ⟶ i) (r : k ⟶ j)
    {a b : (baseChange (τ₁.app i)).obj G ⟶ (baseChange (τ₂.app i)).obj H}
    (h : pullHom (D.map g) (app_naturality D τ₁ g) (app_naturality D τ₂ g) a =
      pullHom (D.map g) (app_naturality D τ₁ g) (app_naturality D τ₂ g) b) :
    pullHom (D.map (r ≫ g)) (app_naturality D τ₁ (r ≫ g)) (app_naturality D τ₂ (r ≫ g)) a =
      pullHom (D.map (r ≫ g)) (app_naturality D τ₁ (r ≫ g))
        (app_naturality D τ₂ (r ≫ g)) b := by
  rw [← pullHom_map_comp, h, pullHom_map_comp]

include hc in
/-- An isomorphism between pullbacks to a cofiltered limit of affine schemes is the
pullback of an isomorphism at some level. -/
theorem exists_level_liftIso [QuasiCompact G.X.hom] [QuasiSeparated G.X.hom]
    [LocallyOfFinitePresentation G.X.hom] [QuasiCompact H.X.hom] [QuasiSeparated H.X.hom]
    [LocallyOfFinitePresentation H.X.hom]
    (e : (baseChange σ₁).obj G ≅ (baseChange σ₂).obj H) :
    ∃ (i : I) (a : (baseChange (τ₁.app i)).obj G ≅ (baseChange (τ₂.app i)).obj H),
      pullHom (c.π.app i) (hσ₁ i) (hσ₂ i) a.hom = e.hom := by
  obtain ⟨i₁, a, ha⟩ := exists_level_lift D τ₁ τ₂ c hc σ₁ σ₂ hσ₁ hσ₂ G H e.hom
  obtain ⟨i₂, b, hb⟩ := exists_level_lift D τ₂ τ₁ c hc σ₂ σ₁ hσ₂ hσ₁ H G e.inv
  obtain ⟨k, f₁, f₂, -⟩ := IsCofilteredOrEmpty.cone_objs i₁ i₂
  let a' := pullHom (D.map f₁) (app_naturality D τ₁ f₁) (app_naturality D τ₂ f₁) a
  let b' := pullHom (D.map f₂) (app_naturality D τ₂ f₂) (app_naturality D τ₁ f₂) b
  have ha' : pullHom (c.π.app k) (hσ₁ k) (hσ₂ k) a' = e.hom :=
    (pullHom_cone_map D τ₁ τ₂ c σ₁ σ₂ hσ₁ hσ₂ G H f₁ a).trans ha
  have hb' : pullHom (c.π.app k) (hσ₂ k) (hσ₁ k) b' = e.inv :=
    (pullHom_cone_map D τ₂ τ₁ c σ₂ σ₁ hσ₂ hσ₁ H G f₂ b).trans hb
  have h₁ : pullHom (c.π.app k) (hσ₁ k) (hσ₁ k) (a' ≫ b') =
      pullHom (c.π.app k) (hσ₁ k) (hσ₁ k) (𝟙 _) := by
    rw [pullHom_comp _ (hσ₁ k) (hσ₂ k) (hσ₁ k), ha', hb', pullHom_id, e.hom_inv_id]
  have h₂ : pullHom (c.π.app k) (hσ₂ k) (hσ₂ k) (b' ≫ a') =
      pullHom (c.π.app k) (hσ₂ k) (hσ₂ k) (𝟙 _) := by
    rw [pullHom_comp _ (hσ₂ k) (hσ₁ k) (hσ₂ k), ha', hb', pullHom_id, e.inv_hom_id]
  obtain ⟨j₁, g₁, hg₁⟩ :=
    exists_level_eq D τ₁ τ₁ c hc σ₁ σ₁ hσ₁ hσ₁ G G (a' ≫ b') (𝟙 _) h₁
  obtain ⟨j₂, g₂, hg₂⟩ :=
    exists_level_eq D τ₂ τ₂ c hc σ₂ σ₂ hσ₂ hσ₂ H H (b' ≫ a') (𝟙 _) h₂
  obtain ⟨l₀, r₁, r₂, -⟩ := IsCofilteredOrEmpty.cone_objs j₁ j₂
  obtain ⟨l, s, hs⟩ := IsCofilteredOrEmpty.cone_maps (r₁ ≫ g₁) (r₂ ≫ g₂)
  let φ : l ⟶ k := (s ≫ r₁) ≫ g₁
  have hφ : φ = (s ≫ r₂) ≫ g₂ := by
    simp only [φ, Category.assoc, hs]
  refine ⟨l,
    { hom := pullHom (D.map φ) (app_naturality D τ₁ φ) (app_naturality D τ₂ φ) a'
      inv := pullHom (D.map φ) (app_naturality D τ₂ φ) (app_naturality D τ₁ φ) b'
      hom_inv_id := ?_
      inv_hom_id := ?_ }, ?_⟩
  · rw [← pullHom_comp]
    exact (pullHom_map_eq_of_eq D τ₁ τ₁ G G g₁ (s ≫ r₁) hg₁).trans (pullHom_id _ _ _ _ G)
  · rw [← pullHom_comp, pullHom_congr (congrArg D.map hφ) _ _ (app_naturality D τ₂ _)
      (app_naturality D τ₂ _) (b' ≫ a')]
    exact (pullHom_map_eq_of_eq D τ₂ τ₂ H H g₂ (s ≫ r₂) hg₂).trans (pullHom_id _ _ _ _ H)
  · exact (pullHom_cone_map D τ₁ τ₂ c σ₁ σ₂ hσ₁ hσ₂ G H φ a').trans ha'

end Spreading

end Langlands.GroupScheme.Descent.LimitSpreading
