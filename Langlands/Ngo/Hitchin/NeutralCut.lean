import Langlands.Ngo.Hitchin.NeutralMark

/-! # Cutting out a prescribed component on a closed fibre -/

noncomputable section
universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open scoped CategoryTheory.MonObj CategoryTheory.Obj
open Langlands.GroupScheme Langlands.GroupScheme.FppfTorsor
open Langlands.GroupScheme.RelativeIdentityComponent

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000

namespace Langlands.Ngo.Hitchin.Neutral

section Open

private theorem diagonal_test {Y E S : Scheme.{u}} (f : E ⟶ S) [Etale f]
    (g : Y ⟶ pullback f f) :
    Set.range g ⊆ Set.range (pullback.diagonal f) ↔
      g ≫ pullback.fst f f = g ≫ pullback.snd f f := by
  constructor
  · intro h
    rw [← IsOpenImmersion.lift_fac _ _ h]
    rw [Category.assoc, Category.assoc, pullback.diagonal_fst, pullback.diagonal_snd]
  · intro h
    have e : g = (g ≫ pullback.fst f f) ≫ pullback.diagonal f := by
      apply pullback.hom_ext <;> simp [h]
    rw [e]
    rintro _ ⟨y, rfl⟩
    exact ⟨_, rfl⟩

private theorem matching {Y D B E S : Scheme.{u}} (q : Y ⟶ B) (a : D ⟶ B)
    [IsClosedImmersion a] (f : E ⟶ S) [Etale f] (c d : pullback q a ⟶ E)
    (h : c ≫ f = d ≫ f) : ∃ W : Y.Opens,
    (∀ y : Y, q y ∉ Set.range a → y ∈ W) ∧
    ∀ {Z : Scheme.{u}} (z : Z ⟶ pullback q a),
      Set.range (z ≫ pullback.fst q a) ⊆ W ↔ z ≫ c = z ≫ d := by
  let l := pullback.fst q a
  let m := pullback.lift c d h
  let V := m ⁻¹' Set.range (pullback.diagonal f)
  have ho : IsOpen V := (IsOpenImmersion.isOpen_range _).preimage m.continuous
  refine ⟨⟨(l '' Vᶜ)ᶜ, (l.isClosedEmbedding.isClosedMap _ ho.isClosed_compl).isOpen_compl⟩, ?_, ?_⟩
  · rintro y hy ⟨w, -, rfl⟩
    apply hy
    refine ⟨pullback.snd q a w, ?_⟩
    exact congrArg (fun (t : pullback q a ⟶ B) => t w) (pullback.condition (f := q) (g := a)).symm
  · intro Z z
    have e : Set.range (z ≫ l) ⊆ (l '' Vᶜ)ᶜ ↔ Set.range (z ≫ m) ⊆ Set.range (pullback.diagonal f) := by
      rw [Set.range_subset_iff, Set.range_subset_iff]
      change (∀ x : Z, l (z x) ∉ l '' Vᶜ) ↔ ∀ x : Z, z x ∈ V
      simp only [Set.mem_image, l.isClosedEmbedding.injective.eq_iff, exists_eq_right,
        Set.mem_compl_iff, not_not]
    rw [diagonal_test] at e
    simp only [m, Category.assoc, pullback.lift_fst, pullback.lift_snd] at e
    exact e

end Open

variable {B B' D S : Scheme.{u}} {G : GroupScheme B} {U : Set G.X.left}
  {Q : FppfTorsor G} {a : S ⟶ B} (M : Mark Q a U) (b : B' ⟶ B)
  (a' : D ⟶ B') (p : D ⟶ S) (d : D ⟶ M.E.left)

/-- A test map with image over the closed subscheme lies in the open exactly when
its component label equals the prescribed value after projection to the old base. -/
def Mark.Matches (W : (Q.pullback b).X.left.Opens) : Prop :=
  ∀ {Z : Scheme.{u}} (x : Z ⟶ (Q.pullback b).X.left) (u : Z ⟶ D)
    (y : Z ⟶ (Q.pullback a).X.left), x ≫ (Q.pullback b).X.hom = u ≫ a' →
    y ≫ (Q.pullback a).X.hom = u ≫ p →
    y ≫ pullback.fst Q.X.hom a = x ≫ pullback.fst Q.X.hom b →
    (Set.range x ⊆ W ↔ y ≫ M.lab.left = u ≫ d)

private theorem matchingMark [IsClosedImmersion a'] (ha : a' ≫ b = p ≫ a)
    (hd : d ≫ M.E.hom = p) : ∃ W : (Q.pullback b).X.left.Opens,
    (∀ x : (Q.pullback b).X.left, (Q.pullback b).X.hom x ∉ Set.range a' → x ∈ W) ∧
    M.Matches b a' p d W := by
  let q := (Q.pullback b).X.hom
  let l := pullback.fst q a'
  let r := pullback.snd q a'
  have e : l ≫ q = r ≫ a' := pullback.condition
  have h : pullback.fst Q.X.hom b ≫ Q.X.hom = q ≫ b := pullback.condition
  let t := pullback.lift (l ≫ pullback.fst Q.X.hom b) (r ≫ p)
    (show _ ≫ Q.X.hom = _ ≫ a by rw [Category.assoc, h, ← Category.assoc, e,
      Category.assoc, ha, Category.assoc])
  have : Etale M.E.hom := M.et
  obtain ⟨W, ho, he⟩ := matching q a' M.E.hom (t ≫ M.lab.left) (r ≫ d) (by
    rw [Category.assoc, Over.w, Category.assoc, hd]
    exact pullback.lift_snd ..)
  refine ⟨W, ho, ?_⟩
  intro Z x u y hx hy ey
  let z := pullback.lift x u hx
  have el : z ≫ l = x := pullback.lift_fst ..
  have er : z ≫ r = u := pullback.lift_snd ..
  have et : z ≫ t = y := by
    change _ = (_ : Z ⟶ pullback Q.X.hom a)
    apply pullback.hom_ext
    · rw [Category.assoc, ey, show t ≫ pullback.fst Q.X.hom a = _ from pullback.lift_fst ..,
        ← Category.assoc, el]
    · rw [Category.assoc, show t ≫ pullback.snd Q.X.hom a = _ from pullback.lift_snd ..,
        ← Category.assoc, er]
      exact hy.symm
  have hh := he z
  rw [show z ≫ pullback.fst q a' = x from el, ← Category.assoc, et, ← Category.assoc, er] at hh
  exact hh

/-- Local conditions on a single open obtained by removing unwanted components. -/
structure Cut (Q : FppfTorsor G) (a : S ⟶ B) (U : Set G.X.left) where
  W : Q.X.left.Opens
  off : ∀ x : Q.X.left, Q.X.hom x ∉ Set.range a → x ∈ W
  onto : ∀ s : S, ∃ x : Q.X.left, Q.X.hom x = a s ∧ x ∈ W
  stable : ∀ {T : Over B} (u : T.left ⟶ S), T.hom = u ≫ a →
    ∀ (x : T ⟶ Q.X) (g : T ⟶ G.X), Set.range x.left ⊆ W →
      (Set.range (g • x).left ⊆ W ↔ Set.range g.left ⊆ U)

private theorem testMark (ha : a' ≫ b = p ≫ a) {W : (Q.pullback b).X.left.Opens}
    (hw : M.Matches b a' p d W) {T : Over B'} (u : T.left ⟶ D) (hu : T.hom = u ≫ a')
    (x : T ⟶ (Q.pullback b).X) (g : T ⟶ ((baseChange b).obj G).X)
    (hx : Set.range x.left ⊆ W) :
    Set.range (g • x).left ⊆ W ↔ Set.range g.left ⊆ pullback.fst G.X.hom b ⁻¹' U := by
  let Z := Over.mk (u ≫ p)
  let e : (Over.map a).obj Z ⟶ (Over.map b).obj T := Over.homMk (𝟙 T.left) (by
    change 𝟙 _ ≫ T.hom ≫ b = (u ≫ p) ≫ a
    rw [Category.id_comp, hu, Category.assoc, ha, Category.assoc])
  let y (z : T ⟶ (Q.pullback b).X) := (Q.pullbackPointsEquiv a Z).symm
    (e ≫ Q.pullbackPointsEquiv b T z)
  let h := (baseChangePointsEquiv a G Z).symm (e ≫ baseChangePointsEquiv b G T g)
  have hy (z : T ⟶ (Q.pullback b).X) :
      Set.range z.left ⊆ W ↔ (y z ≫ M.lab).left = u ≫ d := by
    apply hw z.left u (y z).left ((Over.w z).trans hu) (Over.w (y z))
    have he := (Q.pullbackPointsEquiv a Z).apply_symm_apply (e ≫ Q.pullbackPointsEquiv b T z)
    exact (congrArg CommaMorphism.left he).trans (Category.id_comp _)
  have hs : y (g • x) = h • y x := by
    apply (Q.pullbackPointsEquiv a Z).injective
    simp only [y, h, pullbackPointsEquiv_smul, Equiv.apply_symm_apply, MulEquiv.apply_symm_apply,
      ModObj.comp_smul]
  have hg : h.left ≫ pullback.fst G.X.hom a = g.left ≫ pullback.fst G.X.hom b := by
    have he := (baseChangePointsEquiv a G Z).apply_symm_apply (e ≫ baseChangePointsEquiv b G T g)
    exact (congrArg CommaMorphism.left he).trans (Category.id_comp _)
  rw [hy, ← (hy x).mp hx, hs]
  have hm := M.eq (y x) h
  rw [hg, Set.range_subset_iff] at hm
  rw [Set.range_subset_iff]
  refine Iff.trans ?_ hm
  exact ⟨fun he => Over.OverMorphism.ext he, fun he => congrArg CommaMorphism.left he⟩

private theorem surjMark (ha : a' ≫ b = p ≫ a) (hd : d ≫ M.E.hom = p)
    {W : (Q.pullback b).X.left.Opens} (hw : M.Matches b a' p d W) (s : D) :
    ∃ x : (Q.pullback b).X.left, (Q.pullback b).X.hom x = a' s ∧ x ∈ W := by
  let R := (Q.pullback a).pullback p
  let r := R.X.hom
  let Z := Over.mk (r ≫ p)
  let y : Z ⟶ (Q.pullback a).X := Over.homMk (pullback.fst (Q.pullback a).X.hom p) pullback.condition
  let c : Z ⟶ M.E := Over.homMk (r ≫ d) (by rw [Category.assoc, hd]; rfl)
  obtain ⟨z, hz⟩ := M.onto y c
  have he : (z.left ≫ pullback.fst Q.X.hom a) ≫ Q.X.hom = (r ≫ a') ≫ b := by
    have hh : pullback.fst Q.X.hom a ≫ Q.X.hom = (Q.pullback a).X.hom ≫ a := pullback.condition
    rw [Category.assoc, hh, ← Category.assoc, Over.w, Category.assoc, ha]
    exact Category.assoc r p a
  let x := pullback.lift _ _ he
  have hx : x ≫ (Q.pullback b).X.hom = r ≫ a' := pullback.lift_snd ..
  have hW := (hw x r z.left hx (Over.w z) (pullback.lift_fst ..).symm).mpr
    (congrArg CommaMorphism.left hz)
  have : Surjective r := R.surjective
  obtain ⟨t, ht⟩ := r.surjective s
  exact ⟨x t, (congrArg (fun (f : R.X.left ⟶ B') => f t) hx).trans (congrArg a' ht), hW ⟨t, rfl⟩⟩

/-- Keep exactly the prescribed label on the indicated closed subscheme. -/
theorem Mark.cut [IsClosedImmersion a'] (ha : a' ≫ b = p ≫ a) (hd : d ≫ M.E.hom = p) :
    ∃ C : Cut (Q.pullback b) a' (pullback.fst G.X.hom b ⁻¹' U), M.Matches b a' p d C.W := by
  obtain ⟨W, ho, hw⟩ := matchingMark M b a' p d ha hd
  exact ⟨⟨W, ho, surjMark M b a' p d ha hd hw, testMark M b a' p d ha hw⟩, hw⟩

namespace Cut

variable {V : Type u} [Finite V] {A : V → (S ⟶ B)} (C : ∀ v, Cut Q (A v) U)

/-- Impose finitely many component restrictions at once. -/
def inter : Q.X.left.Opens :=
  ⟨⋂ v, ((C v).W : Set Q.X.left), isOpen_iInter_of_finite fun v => (C v).W.isOpen⟩

lemma mem_inter (x : Q.X.left) : x ∈ inter C ↔ ∀ v, x ∈ (C v).W := Set.mem_iInter

lemma surj (h : Pairwise (fun v w => Disjoint (Set.range (A v)) (Set.range (A w)))) :
    Set.range ((inter C).ι ≫ Q.X.hom) = Set.univ := by
  rw [Set.eq_univ_iff_forall]
  intro s
  suffices ∃ x : Q.X.left, Q.X.hom x = s ∧ x ∈ inter C by
    obtain ⟨x, rfl, hx⟩ := this
    change x ∈ (inter C : Set Q.X.left) at hx
    rw [← Scheme.Opens.range_ι] at hx
    obtain ⟨y, rfl⟩ := hx
    exact ⟨y, rfl⟩
  by_cases hs : ∃ v, s ∈ Set.range (A v)
  · obtain ⟨v, y, rfl⟩ := hs
    obtain ⟨x, hx, hw⟩ := (C v).onto y
    refine ⟨x, hx, (mem_inter C x).mpr fun w => ?_⟩
    by_cases e : v = w
    · subst w; exact hw
    · exact (C w).off x (Set.disjoint_left.mp (h e) ⟨y, hx.symm⟩)
  · have := Q.surjective
    obtain ⟨x, rfl⟩ := Q.X.hom.surjective s
    exact ⟨x, rfl, (mem_inter C x).mpr fun v => (C v).off x fun hy => hs ⟨v, hy⟩⟩

lemma range_inter {Y : Scheme.{u}} (x : Y ⟶ Q.X.left)
    (h : ∀ (v : V) {Z : Scheme.{u}} (t : Z ⟶ Y) (u : Z ⟶ S),
      t ≫ x ≫ Q.X.hom = u ≫ A v → Set.range (t ≫ x) ⊆ (C v).W) :
    Set.range x ⊆ inter C := by
  rintro _ ⟨y, rfl⟩
  refine (mem_inter C _).mpr fun v => ?_
  by_cases he : Q.X.hom (x y) ∈ Set.range (A v)
  · have hy : y ∈ Set.range (pullback.fst (x ≫ Q.X.hom) (A v)) := by
      rw [range_of_isPullback (IsPullback.of_hasPullback _ _)]
      exact he
    obtain ⟨z, rfl⟩ := hy
    exact h v _ _ pullback.condition ⟨z, rfl⟩
  exact (C v).off _ he

lemma test (h : ∀ y : G.X.left, (∀ v, G.X.hom y ∉ Set.range (A v)) → y ∈ U)
    {T : Over B} (x : T ⟶ Q.X) (g : T ⟶ G.X) (hx : Set.range x.left ⊆ inter C) :
    Set.range (g • x).left ⊆ inter C ↔ Set.range g.left ⊆ U := by
  have sub {z : T ⟶ Q.X} (hz : Set.range z.left ⊆ inter C) (v : V) {Z : Over B} (t : Z ⟶ T) :
      Set.range (t ≫ z).left ⊆ (C v).W := by
    rintro _ ⟨w, rfl⟩
    exact (mem_inter C _).mp (hz ⟨t.left w, rfl⟩) v
  constructor
  · intro hg
    rintro _ ⟨y, rfl⟩
    by_cases he : ∃ v, T.hom y ∈ Set.range (A v)
    · obtain ⟨v, hv⟩ := he
      have hy : y ∈ Set.range (pullback.fst T.hom (A v)) := by
        rw [range_of_isPullback (IsPullback.of_hasPullback _ _)]
        exact hv
      obtain ⟨z, rfl⟩ := hy
      let Z := Over.mk (pullback.fst T.hom (A v) ≫ T.hom)
      let t : Z ⟶ T := Over.homMk (pullback.fst T.hom (A v)) rfl
      have ht := sub hg v t
      rw [ModObj.comp_smul] at ht
      exact ((C v).stable (pullback.snd T.hom (A v)) pullback.condition
        (t ≫ x) (t ≫ g) (sub hx v t)).mp ht ⟨z, rfl⟩
    apply h _
    intro v hv
    apply he
    exact ⟨v, by rw [← Over.w g]; exact hv⟩
  · intro hg
    apply range_inter C
    intro v Z t u ht
    let t' : Over.mk (t ≫ T.hom) ⟶ T := Over.homMk t rfl
    change Set.range (t' ≫ (g • x)).left ⊆ _
    rw [ModObj.comp_smul]
    rw [Over.w] at ht
    apply ((C v).stable u ht (t' ≫ x) (t' ≫ g) (sub hx v t')).mpr
    rintro _ ⟨z, rfl⟩
    exact hg ⟨t z, rfl⟩

end Cut

end Langlands.Ngo.Hitchin.Neutral
