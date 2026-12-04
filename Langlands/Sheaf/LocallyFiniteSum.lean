import Langlands.Sheaf.CompactSoft
import Mathlib.Topology.Sheaves.SheafCondition.UniqueGluing
import Mathlib.Topology.Sheaves.Forget
import Langlands.Sheaf.TopologicalLocalExactness
import Langlands.Algebra.FinsuppHomology

/-! # The sheaf of locally finite families of sections -/

noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

set_option autoImplicit false

universe u

namespace Langlands.Sheaf.LocallyFiniteSum

variable {X : TopCat.{u}} {R : Type u} [CommRing R] (B : Type u)
  (G : TopCat.Sheaf (ModuleCat.{u} R) X)

/-- Restriction of sections of `G` to a smaller open set. -/
abbrev res {U V : Opens X} (h : V ≤ U) : G.obj.obj (op U) ⟶ G.obj.obj (op V) :=
  G.obj.map (homOfLE h).op

theorem res_res {U V W : Opens X} (h₁ : V ≤ U) (h₂ : W ≤ V) (a : G.obj.obj (op U)) :
    res G h₂ (res G h₁ a) = res G (h₂.trans h₁) a := by
  rw [← ConcreteCategory.comp_apply, ← Functor.map_comp]
  rfl

/-- A family of sections indexed by `B` is locally finite if near every point only finitely
many of its members are nonzero. -/
def IsLocallyFinite {U : Opens X} (s : B → G.obj.obj (op U)) : Prop :=
  ∀ x ∈ U, ∃ (V : Opens X) (hV : V ≤ U), x ∈ V ∧ ∃ S : Finset B, ∀ b ∉ S, res G hV (s b) = 0

variable {B G}

theorem IsLocallyFinite.restrict {U V : Opens X} {s : B → G.obj.obj (op U)}
    (hs : IsLocallyFinite B G s) (h : V ≤ U) :
    IsLocallyFinite B G (fun b => res G h (s b)) := by
  intro x hx
  obtain ⟨W, hW, hxW, S, hS⟩ := hs x (h hx)
  refine ⟨V ⊓ W, inf_le_left, ⟨hx, hxW⟩, S, fun b hb => ?_⟩
  change res G inf_le_left (res G h (s b)) = 0
  rw [res_res G h inf_le_left, ← res_res G hW inf_le_right, hS b hb, map_zero]

variable (B G)

/-- The locally finite families over an open set. -/
def submodule (U : Opens X) : Submodule R (B → G.obj.obj (op U)) where
  carrier := {s | IsLocallyFinite B G s}
  zero_mem' := fun x hx => ⟨U, le_rfl, hx, ∅, fun b _ => map_zero _⟩
  add_mem' := by
    classical
    intro s t hs ht x hx
    obtain ⟨V₁, h₁, hx₁, S₁, hS₁⟩ := hs x hx
    obtain ⟨V₂, h₂, hx₂, S₂, hS₂⟩ := ht x hx
    refine ⟨V₁ ⊓ V₂, inf_le_left.trans h₁, ⟨hx₁, hx₂⟩, S₁ ∪ S₂, fun b hb => ?_⟩
    rw [Finset.mem_union, not_or] at hb
    have e₁ : res G (inf_le_left.trans h₁ : V₁ ⊓ V₂ ≤ U) (s b) = 0 := by
      rw [← res_res G h₁ inf_le_left, hS₁ b hb.1, map_zero]
    have e₂ : res G (inf_le_left.trans h₁ : V₁ ⊓ V₂ ≤ U) (t b) = 0 := by
      rw [show (inf_le_left.trans h₁ : V₁ ⊓ V₂ ≤ U) = inf_le_right.trans h₂ from rfl,
        ← res_res G h₂ inf_le_right, hS₂ b hb.2, map_zero]
    change res G _ (s b + t b) = 0
    rw [map_add, e₁, e₂, add_zero]
  smul_mem' := by
    intro r s hs x hx
    obtain ⟨V, hV, hxV, S, hS⟩ := hs x hx
    exact ⟨V, hV, hxV, S, fun b hb => by
      change res G hV (r • s b) = 0
      rw [map_smul, hS b hb, smul_zero]⟩

/-- Componentwise restriction of locally finite families. -/
def resLinear {U V : Opens X} (h : V ≤ U) : submodule B G U →ₗ[R] submodule B G V where
  toFun s := ⟨fun b => res G h (s.1 b), s.2.restrict h⟩
  map_add' _ _ := Subtype.ext (funext fun _ => map_add _ _ _)
  map_smul' _ _ := Subtype.ext (funext fun _ => map_smul _ _ _)

/-- The presheaf of locally finite families. -/
def presheaf : X.Presheaf (ModuleCat.{u} R) where
  obj U := ModuleCat.of R (submodule B G U.unop)
  map i := ModuleCat.ofHom (resLinear B G i.unop.le)
  map_id U := by
    ext s b
    change (G.obj.map (𝟙 U)) (s.1 b) = s.1 b
    rw [CategoryTheory.Functor.map_id]
    rfl
  map_comp f g := by
    ext s b
    exact (res_res G _ _ _).symm

/-- Locally finite families glue componentwise. -/
theorem isSheaf : (presheaf B G).IsSheaf := by
  rw [TopCat.Presheaf.isSheaf_iff_isSheafUniqueGluing]
  intro ι U sf hsf
  let f (i : ι) : submodule B G (U i) := sf i
  have hcomp (b : B) : TopCat.Presheaf.IsCompatible G.obj U (fun i => (f i).1 b) := fun i j =>
    congrArg (fun t : submodule B G (U i ⊓ U j) => t.1 b) (hsf i j)
  choose t ht htu using fun b => G.existsUnique_gluing U (fun i => (f i).1 b) (hcomp b)
  have hlf : IsLocallyFinite B G t := by
    intro x hx
    obtain ⟨i, hi⟩ := Opens.mem_iSup.mp hx
    obtain ⟨V, hV, hxV, S, hS⟩ := (f i).2 x hi
    refine ⟨V, hV.trans (le_iSup U i), hxV, S, fun b hb => ?_⟩
    rw [← res_res G (le_iSup U i) hV]
    change res G hV (G.obj.map (TopologicalSpace.Opens.leSupr U i).op (t b)) = 0
    rw [ht b i]
    exact hS b hb
  refine ⟨(⟨t, hlf⟩ : submodule B G (iSup U)), fun i => ?_, fun s hs => ?_⟩
  · exact Subtype.ext (funext fun b => ht b i)
  · let s' : submodule B G (iSup U) := s
    change s' = ⟨t, hlf⟩
    exact Subtype.ext (funext fun b => htu b (s'.1 b) fun i =>
      congrArg (fun r : submodule B G (U i) => r.1 b) (hs i))

/-- The sheaf of locally finite `B`-indexed families of sections of `G`. -/
def sheaf : TopCat.Sheaf (ModuleCat.{u} R) X :=
  ⟨presheaf B G, isSheaf B G⟩

section Functoriality

variable {B} {G G' : TopCat.Sheaf (ModuleCat.{u} R) X}

theorem IsLocallyFinite.map (φ : G ⟶ G') {U : Opens X} {s : B → G.obj.obj (op U)}
    (hs : IsLocallyFinite B G s) : IsLocallyFinite B G' (fun b => φ.hom.app (op U) (s b)) := by
  intro x hx
  obtain ⟨V, hV, hxV, S, hS⟩ := hs x hx
  refine ⟨V, hV, hxV, S, fun b hb => ?_⟩
  change G'.obj.map (homOfLE hV).op (φ.hom.app (op U) (s b)) = 0
  rw [← NatTrans.naturality_apply]
  change φ.hom.app _ (res G hV (s b)) = 0
  rw [hS b hb, map_zero]

/-- A morphism of sheaves acts on locally finite families componentwise. -/
def mapLinear (φ : G ⟶ G') (U : Opens X) : submodule B G U →ₗ[R] submodule B G' U where
  toFun s := ⟨fun b => φ.hom.app (op U) (s.1 b), s.2.map φ⟩
  map_add' _ _ := Subtype.ext (funext fun _ => map_add _ _ _)
  map_smul' _ _ := Subtype.ext (funext fun _ => map_smul _ _ _)

variable (B) in
/-- The morphism of sheaves of locally finite families induced by a morphism of sheaves. -/
def map (φ : G ⟶ G') : sheaf B G ⟶ sheaf B G' :=
  ObjectProperty.homMk
    { app U := ModuleCat.ofHom (mapLinear φ U.unop)
      naturality U V i := by
        ext s
        apply Subtype.ext
        funext b
        exact NatTrans.naturality_apply φ.hom i (s.1 b) }

theorem map_app_apply (φ : G ⟶ G') (U : Opens X) (s : submodule B G U) (b : B) :
    ((show submodule B G' U from (map B φ).hom.app (op U) s) : B → G'.obj.obj (op U)) b =
      φ.hom.app (op U) (s.1 b) :=
  rfl

end Functoriality

section Exactness

variable {B}

/-- Locally finite families of a short exact... of an exact short complex form an exact short
complex: local primitives of finitely many members are combined. -/
theorem exact_map (S : ShortComplex (TopCat.Sheaf (ModuleCat.{u} R) X)) (hS : S.Exact)
    (hz : map B S.f ≫ map B S.g = 0) :
    (ShortComplex.mk (map B S.f) (map B S.g) hz).Exact := by
  classical
  have hS' := (TopologicalLocalExactness.exact_iff_locally S).1 hS
  refine (TopologicalLocalExactness.exact_iff_locally _).2 fun V c hc x hx => ?_
  let c' : submodule B S.X₂ V := c
  have hcb (b : B) : S.g.hom.app (op V) (c'.1 b) = 0 :=
    congrArg (fun t : submodule B S.X₃ V => t.1 b) hc
  obtain ⟨W₀, hW₀, hxW₀, F, hF⟩ := c'.2 x hx
  have hloc (b : B) : ∃ (W : Opens X) (hW : W ≤ W₀), x ∈ W ∧
      ∃ a : S.X₁.obj.obj (op W), S.f.hom.app (op W) a =
        S.X₂.obj.map (homOfLE hW).op (res S.X₂ hW₀ (c'.1 b)) := by
    refine hS' W₀ (res S.X₂ hW₀ (c'.1 b)) ?_ x hxW₀
    change S.g.hom.app _ (S.X₂.obj.map (homOfLE hW₀).op (c'.1 b)) = 0
    rw [NatTrans.naturality_apply, hcb b, map_zero]
  choose W hW hxW a ha using hloc
  let W' : Opens X := ⟨(W₀ : Set X) ∩ ⋂ b ∈ F, (W b : Set X),
    W₀.isOpen.inter (isOpen_biInter_finset fun b _ => (W b).isOpen)⟩
  have hW'₀ : W' ≤ W₀ := fun y hy => hy.1
  have hW'b (b : B) (hb : b ∈ F) : W' ≤ W b := fun y hy => Set.mem_iInter₂.mp hy.2 b hb
  have hxW' : x ∈ W' := ⟨hxW₀, Set.mem_iInter₂.mpr fun b _ => hxW b⟩
  let p : B → S.X₁.obj.obj (op W') := fun b =>
    if hb : b ∈ F then res S.X₁ (hW'b b hb) (a b) else 0
  have hp : IsLocallyFinite B S.X₁ p := fun y hy =>
    ⟨W', le_rfl, hy, F, fun b hb => by simp [p, hb]⟩
  refine ⟨W', hW'₀.trans hW₀, hxW', (⟨p, hp⟩ : submodule B S.X₁ W'), ?_⟩
  apply Subtype.ext
  funext b
  change S.f.hom.app (op W') (p b) = res S.X₂ (hW'₀.trans hW₀) (c'.1 b)
  by_cases hb : b ∈ F
  · simp only [p, hb, ↓reduceDIte]
    change S.f.hom.app (op W') (S.X₁.obj.map (homOfLE (hW'b b hb)).op (a b)) = _
    rw [NatTrans.naturality_apply, ha b]
    change res S.X₂ (hW'b b hb) (res S.X₂ (hW b) (res S.X₂ hW₀ (c'.1 b))) = _
    rw [res_res, res_res]
  · simp only [p, hb, ↓reduceDIte, map_zero]
    rw [← res_res S.X₂ hW₀ hW'₀, hF b hb, map_zero]

end Exactness

section Functor

/-- Locally finite families as an endofunctor of module sheaves. -/
def functor : TopCat.Sheaf (ModuleCat.{u} R) X ⥤ TopCat.Sheaf (ModuleCat.{u} R) X where
  obj G := sheaf B G
  map φ := map B φ
  map_id _ := by
    apply ObjectProperty.hom_ext
    ext U s
    apply Subtype.ext
    funext b
    rfl
  map_comp _ _ := by
    apply ObjectProperty.hom_ext
    ext U s
    apply Subtype.ext
    funext b
    rfl

instance functor_additive : (functor (X := X) (R := R) B).Additive where
  map_add := by
    intro _ _ _ _
    apply ObjectProperty.hom_ext
    ext U s
    apply Subtype.ext
    funext b
    rfl

end Functor

section Compact

variable {B} {G} [CompactSpace X]

/-- On a compact space a locally finite family of global sections has finite support. -/
theorem exists_finset_eq_zero (s : submodule B G ⊤) : ∃ S : Finset B, ∀ b ∉ S, s.1 b = 0 := by
  classical
  have h := fun x : X => s.2 x (show x ∈ (⊤ : Opens X) from trivial)
  choose V hV hxV S hS using h
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover (fun x => (V x : Set X))
    (fun x => (V x).isOpen) (fun x _ => Set.mem_iUnion.mpr ⟨x, hxV x⟩)
  refine ⟨t.biUnion S, fun b hb => ?_⟩
  refine G.eq_of_locally_eq' (fun x : t => V x) ⊤ (fun x => homOfLE le_top) ?_ (s.1 b) 0 ?_
  · intro y _
    obtain ⟨x, hx, hy⟩ := Set.mem_iUnion₂.mp (ht (Set.mem_univ y))
    exact Opens.mem_iSup.mpr ⟨⟨x, hx⟩, hy⟩
  · intro x
    rw [map_zero]
    exact hS x b fun h => hb (Finset.mem_biUnion.mpr ⟨x, x.2, h⟩)

/-- On a compact space, locally finite families of global sections are the finitely supported
families. -/
def globalEquiv : submodule B G ⊤ ≃ₗ[R] (B →₀ G.obj.obj (op ⊤)) where
  toFun s := Finsupp.ofSupportFinite s.1 (by
    obtain ⟨S, hS⟩ := exists_finset_eq_zero s
    exact S.finite_toSet.subset fun b hb => by_contra fun h => hb (hS b h))
  invFun f := ⟨f, fun x _ => ⟨⊤, le_rfl, trivial, f.support, fun b hb => by
    rw [Finsupp.notMem_support_iff.mp hb, map_zero]⟩⟩
  map_add' _ _ := by
    ext b
    rfl
  map_smul' _ _ := by
    ext b
    rfl
  left_inv _ := rfl
  right_inv _ := by
    ext b
    rfl

end Compact

section CSoft

open Langlands.Sheaf.CompactSoft Langlands.Sheaf.CompactSupport

variable {B} {G}

/-- The open intersection of finitely many open sets, with `⊤` for the empty family. -/
def finsetInter (F : Finset B) (W : B → Opens X) : Opens X :=
  ⟨⋂ b ∈ F, (W b : Set X), isOpen_biInter_finset fun b _ => (W b).isOpen⟩

theorem finsetInter_le {F : Finset B} {W : B → Opens X} {b : B} (hb : b ∈ F) :
    finsetInter F W ≤ W b := fun _ hy => Set.mem_iInter₂.mp hy b hb

theorem mem_finsetInter {F : Finset B} {W : B → Opens X} {x : X} (h : ∀ b ∈ F, x ∈ W b) :
    x ∈ finsetInter F W := Set.mem_iInter₂.mpr h

/-- The support of a finitely supported global family lies in the union of the supports of its
members. -/
theorem support_subset (r : submodule B G ⊤) (F : Finset B) (hF : ∀ b ∉ F, r.1 b = 0) :
    support (sheaf B G).presheaf r ⊆ ⋃ b ∈ F, support G.presheaf (r.1 b) := by
  classical
  intro x hx
  by_contra h
  simp only [Set.mem_iUnion, not_exists] at h
  have hz (b : B) : ∃ (W : Opens X) (_ : x ∈ W), G.obj.map (homOfLE le_top : W ⟶ ⊤).op (r.1 b) =
      0 := by
    by_cases hb : b ∈ F
    · have h0 : G.presheaf.Γgerm x (r.1 b) = 0 := by
        by_contra hne
        exact h b hb hne
      obtain ⟨W, hxW, i, j, hW⟩ := G.presheaf.germ_eq x (U := ⊤) (V := ⊤) trivial trivial
        (r.1 b) 0 (by simpa [TopCat.Presheaf.Γgerm] using h0)
      exact ⟨W, hxW, by rw [map_zero] at hW; exact hW⟩
    · exact ⟨⊤, trivial, by rw [hF b hb, map_zero]⟩
  choose W hxW hW using hz
  let W' := finsetInter F W
  have hres : (sheaf B G).presheaf.map (homOfLE le_top : W' ⟶ ⊤).op r = 0 := by
    apply Subtype.ext
    funext b
    change res G (le_top : W' ≤ ⊤) (r.1 b) = 0
    by_cases hb : b ∈ F
    · rw [← res_res G (le_top : W b ≤ ⊤) (finsetInter_le hb)]
      change res G _ (G.obj.map (homOfLE le_top : W b ⟶ ⊤).op (r.1 b)) = 0
      rw [hW b, map_zero]
    · rw [hF b hb, map_zero]
  apply hx
  rw [← (sheaf B G).presheaf.Γgerm_res_apply x (mem_finsetInter fun b _ => hxW b) r
    (i := homOfLE le_top), hres, map_zero]

/-- Locally finite families of a `c`-soft sheaf form a `c`-soft sheaf: near a compact set only
finitely many members are nonzero, and each of their germs lifts. -/
theorem isCSoft_sheaf (hG : IsCSoft G) : IsCSoft (sheaf B G) := by
  classical
  rw [isCSoft_iff] at hG ⊢
  intro K hK t
  obtain ⟨U, hKU, σ, rfl⟩ := exists_setGerm_eq (sheaf B G).presheaf t
  let σ' : submodule B G U := σ
  have hloc (x : K) : ∃ (V : Opens X) (hV : V ≤ U), (x : X) ∈ V ∧
      ∃ S : Finset B, ∀ b ∉ S, res G hV (σ'.1 b) = 0 := σ'.2 x (hKU x.2)
  choose V hV hxV S hS using hloc
  obtain ⟨T, hT⟩ := hK.elim_finite_subcover (fun x : K => (V x : Set X)) (fun x => (V x).isOpen)
    (fun x hx => Set.mem_iUnion.mpr ⟨⟨x, hx⟩, hxV ⟨x, hx⟩⟩)
  let V₀ : Opens X := ⟨⋃ x ∈ T, (V x : Set X), isOpen_biUnion fun x _ => (V x).isOpen⟩
  have hV₀U : V₀ ≤ U := fun y hy => by
    obtain ⟨x, _, hy⟩ := Set.mem_iUnion₂.mp hy
    exact hV x hy
  have hKV₀ : K ⊆ V₀ := hT
  let F := T.biUnion S
  have hzero (b : B) (hb : b ∉ F) : res G hV₀U (σ'.1 b) = 0 := by
    refine G.eq_of_locally_eq' (fun x : T => V x) V₀
      (fun x => homOfLE fun y hy => Set.mem_iUnion₂.mpr ⟨x, x.2, hy⟩) ?_ _ 0 ?_
    · intro y hy
      obtain ⟨x, hx, hy⟩ := Set.mem_iUnion₂.mp hy
      exact Opens.mem_iSup.mpr ⟨⟨x, hx⟩, hy⟩
    · intro x
      rw [map_zero]
      change res G _ (res G hV₀U (σ'.1 b)) = 0
      rw [res_res]
      exact hS x b fun h => hb (Finset.mem_biUnion.mpr ⟨x, x.2, h⟩)
  have hlift (b : B) := hG K hK (setGerm G.presheaf U hKU (σ'.1 b))
  choose r hrc hr using hlift
  let ρ : B → G.obj.obj (op ⊤) := fun b => if b ∈ F then r b else 0
  have hρ : IsLocallyFinite B G ρ := fun y _ =>
    ⟨⊤, le_rfl, trivial, F, fun b hb => by simp [ρ, hb]⟩
  refine ⟨(⟨ρ, hρ⟩ : submodule B G ⊤), ?_, ?_⟩
  · refine (F.finite_toSet.isCompact_biUnion fun b _ => hrc b).of_isClosed_subset
      (isClosed_support _ _) ((support_subset _ F fun b hb => by simp [ρ, hb]).trans ?_)
    intro y hy
    obtain ⟨b, hb, hy⟩ := Set.mem_iUnion₂.mp hy
    exact Set.mem_iUnion₂.mpr ⟨b, hb, by simpa [ρ, hb] using hy⟩
  · have hW (b : B) := setGerm_eq G.presheaf (Set.subset_univ K) hKU (r b) (σ'.1 b) (hr b)
    choose W hKW iU iV hWe using hW
    let W' : Opens X := V₀ ⊓ finsetInter F W
    have hW'U : W' ≤ U := inf_le_left.trans hV₀U
    have hKW' : K ⊆ W' := fun y hy => ⟨hKV₀ hy, mem_finsetInter fun b _ => hKW b hy⟩
    refine setGerm_ext (sheaf B G).presheaf (Set.subset_univ K) hKU hKW' (homOfLE le_top)
      (homOfLE hW'U) ?_
    apply Subtype.ext
    funext b
    change res G le_top (ρ b) = res G hW'U (σ'.1 b)
    by_cases hb : b ∈ F
    · simp only [ρ, hb, ↓reduceIte]
      have h₁ := congrArg (res G (inf_le_right.trans (finsetInter_le hb) : W' ≤ W b)) (hWe b)
      change res G _ (G.obj.map (iU b).op (r b)) = res G _ (G.obj.map (iV b).op (σ'.1 b)) at h₁
      change res G _ (res G (iU b).le (r b)) = res G _ (res G (iV b).le (σ'.1 b)) at h₁
      rw [res_res, res_res] at h₁
      exact h₁
    · simp only [ρ, hb, ↓reduceIte, map_zero]
      rw [← res_res G hV₀U (inf_le_left : W' ≤ V₀), hzero b hb, map_zero]

end CSoft

end Langlands.Sheaf.LocallyFiniteSum
