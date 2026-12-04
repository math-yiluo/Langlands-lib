import Langlands.Cohomology.SingularCochainSheaf.FlasqueModule
import Mathlib.Topology.Compactness.Paracompact

/-! # Partitions of unity of module sheaves and lifting of global sections -/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

namespace Langlands.Cohomology.SheafPartition

variable {X : TopCat.{u}} {R : Type u} [CommRing R]

/-- Restriction of sections of a module sheaf to a smaller open set. -/
abbrev res (F : TopCat.Sheaf (ModuleCat.{u} R) X) {V W : Opens X} (h : V ≤ W) :
    ToType (F.obj.obj (op W)) → ToType (F.obj.obj (op V)) :=
  fun a => F.obj.map (homOfLE h).op a

lemma res_res (F : TopCat.Sheaf (ModuleCat.{u} R) X) {V W Z : Opens X} (h₁ : V ≤ W) (h₂ : W ≤ Z)
    (a : ToType (F.obj.obj (op Z))) : res F h₁ (res F h₂ a) = res F (h₁.trans h₂) a := by
  simp only [res, ← ConcreteCategory.comp_apply, ← Functor.map_comp]
  rfl

lemma res_add (F : TopCat.Sheaf (ModuleCat.{u} R) X) {V W : Opens X} (h : V ≤ W)
    (a b : ToType (F.obj.obj (op W))) : res F h (a + b) = res F h a + res F h b :=
  map_add _ a b

lemma res_sub (F : TopCat.Sheaf (ModuleCat.{u} R) X) {V W : Opens X} (h : V ≤ W)
    (a b : ToType (F.obj.obj (op W))) : res F h (a - b) = res F h a - res F h b :=
  map_sub _ a b

lemma res_naturality {F G : TopCat.Sheaf (ModuleCat.{u} R) X} (η : F ⟶ G) {V W : Opens X}
    (h : V ≤ W) (a : ToType (F.obj.obj (op W))) :
    η.hom.app (op V) (res F h a) = res G h (η.hom.app (op W) a) :=
  NatTrans.naturality_apply η.hom (homOfLE h).op a

/-- Evaluation of morphisms at a section, as an additive map. -/
def evalAt (F G : TopCat.Sheaf (ModuleCat.{u} R) X) (V : Opens X)
    (a : ToType (F.obj.obj (op V))) : (F ⟶ G) →+ ToType (G.obj.obj (op V)) where
  toFun η := η.hom.app (op V) a
  map_zero' := rfl
  map_add' _ _ := rfl

lemma sum_app_apply {F G : TopCat.Sheaf (ModuleCat.{u} R) X} {ι : Type*} (T : Finset ι)
    (η : ι → (F ⟶ G)) (V : Opens X) (a : ToType (F.obj.obj (op V))) :
    (∑ i ∈ T, η i).hom.app (op V) a = ∑ i ∈ T, (η i).hom.app (op V) a :=
  map_sum (evalAt F G V a) η T

lemma sub_app_apply {F G : TopCat.Sheaf (ModuleCat.{u} R) X} (η η' : F ⟶ G) (V : Opens X)
    (a : ToType (F.obj.obj (op V))) :
    (η - η').hom.app (op V) a = η.hom.app (op V) a - η'.hom.app (op V) a :=
  map_sub (evalAt F G V a) η η'

lemma add_app_apply {F G : TopCat.Sheaf (ModuleCat.{u} R) X} (η η' : F ⟶ G) (V : Opens X)
    (a : ToType (F.obj.obj (op V))) :
    (η + η').hom.app (op V) a = η.hom.app (op V) a + η'.hom.app (op V) a :=
  map_add (evalAt F G V a) η η'

/-- A morphism of module sheaves vanishes on an open set `W` when it kills every section over
every open subset of `W`. -/
def VanishesOn {F G : TopCat.Sheaf (ModuleCat.{u} R) X} (η : F ⟶ G) (W : Opens X) : Prop :=
  ∀ V : Opens X, V ≤ W → ∀ a : ToType (F.obj.obj (op V)), η.hom.app (op V) a = 0

namespace VanishesOn

variable {F G : TopCat.Sheaf (ModuleCat.{u} R) X}

lemma mono {η : F ⟶ G} {W W' : Opens X} (h : VanishesOn η W) (hW : W' ≤ W) :
    VanishesOn η W' :=
  fun V hV => h V (hV.trans hW)

lemma add {η η' : F ⟶ G} {W : Opens X} (h : VanishesOn η W) (h' : VanishesOn η' W) :
    VanishesOn (η + η') W := fun V hV a => by
  rw [add_app_apply, h V hV a, h' V hV a, add_zero]

lemma sub {η η' : F ⟶ G} {W : Opens X} (h : VanishesOn η W) (h' : VanishesOn η' W) :
    VanishesOn (η - η') W := fun V hV a => by
  rw [sub_app_apply, h V hV a, h' V hV a, sub_zero]

lemma sum {ι : Type*} {T : Finset ι} {η : ι → (F ⟶ G)} {W : Opens X}
    (h : ∀ i ∈ T, VanishesOn (η i) W) : VanishesOn (∑ i ∈ T, η i) W := fun V hV a => by
  rw [sum_app_apply]
  exact Finset.sum_eq_zero fun i hi => h i hi V hV a

end VanishesOn

/-- A partition of unity of a module sheaf `F` subordinate to a family `U` of open sets: a
family of endomorphisms of `F`, each vanishing outside a closed subset of the corresponding
open set, locally finitely many of them nonzero, and locally summing to the identity. -/
structure PartitionOfUnity (F : TopCat.Sheaf (ModuleCat.{u} R) X) (U : X → Opens X) where
  /-- The endomorphisms of the partition. -/
  η : X → (F ⟶ F)
  support : ∀ i, ∃ C : Set X, IsClosed C ∧ C ⊆ U i ∧
    ∀ W : Opens X, Disjoint (W : Set X) C → VanishesOn (η i) W
  locallyFinite : ∀ x : X, ∃ W : Opens X, x ∈ W ∧ ∃ S : Finset X,
    (∀ i ∉ S, VanishesOn (η i) W) ∧ VanishesOn ((∑ i ∈ S, η i) - 𝟙 F) W

/-- A module sheaf has partitions of unity subordinate to every locally finite open cover of the
space indexed by its points. -/
def HasPartitions (F : TopCat.Sheaf (ModuleCat.{u} R) X) : Prop :=
  ∀ U : X → Opens X, (⋃ i, (U i : Set X)) = Set.univ →
    LocallyFinite (fun i => (U i : Set X)) → Nonempty (PartitionOfUnity F U)

section Lifting

variable {S : ShortComplex (TopCat.Sheaf (ModuleCat.{u} R) X)}

lemma injective_f_app (hS : S.ShortExact) (W : Opens X) :
    Function.Injective (S.f.hom.app (op W)) := by
  have h1 : Mono S.f.hom := (((Functor.preservesFiniteLimits_tfae
    (TopCat.Sheaf.forget (ModuleCat.{u} R) X)).out 2 4 rfl rfl).mpr inferInstance S
      ⟨hS.1, hS.2⟩).right
  have : Mono (((evaluation (Opens X)ᵒᵖ (ModuleCat.{u} R)).obj (op W)).map S.f.hom) :=
    inferInstance
  exact (ModuleCat.mono_iff_injective _).1 this

lemma g_f_apply (W : Opens X) (c : ToType (S.X₁.obj.obj (op W))) :
    S.g.hom.app (op W) (S.f.hom.app (op W) c) = 0 := by
  have h0 : (S.f ≫ S.g).hom.app (op W) = 0 := by rw [S.zero]; rfl
  exact congrArg (fun φ : S.X₁.obj.obj (op W) ⟶ S.X₃.obj.obj (op W) => φ c) h0

variable (S) in
/-- The data of the lifting argument: a short exact sequence, a global section of its third
term, local lifts of it on a family of open sets, and a family of endomorphisms of the first
term. -/
structure LiftData where
  hS : S.ShortExact
  s : ToType (S.X₃.obj.obj (op ⊤))
  V : X → Opens X
  τ : ∀ j, ToType (S.X₂.obj.obj (op (V j)))
  hτ : ∀ j, S.g.hom.app (op (V j)) (τ j) = res S.X₃ le_top s
  η : X → (S.X₁ ⟶ S.X₁)

namespace LiftData

variable (L : LiftData S)

lemma exists_diff (j l : X) (W : Opens X) (hj : W ≤ L.V j) (hl : W ≤ L.V l) :
    ∃ c : ToType (S.X₁.obj.obj (op W)),
      S.f.hom.app (op W) c = res S.X₂ hj (L.τ j) - res S.X₂ hl (L.τ l) := by
  refine ModuleFlasque.sections_exact_of_left_exact L.hS.1 L.hS.2 _ ?_
  rw [map_sub, res_naturality, res_naturality, L.hτ, L.hτ, res_res, res_res, sub_self]

open Classical in
/-- The difference of the local lifts of indices `j` and `l` over `W`, as a section of the
first term. -/
def diff (j l : X) (W : Opens X) : ToType (S.X₁.obj.obj (op W)) :=
  if h : W ≤ L.V j ∧ W ≤ L.V l then (L.exists_diff j l W h.1 h.2).choose else 0

lemma f_diff {j l : X} {W : Opens X} (hj : W ≤ L.V j) (hl : W ≤ L.V l) :
    S.f.hom.app (op W) (L.diff j l W) = res S.X₂ hj (L.τ j) - res S.X₂ hl (L.τ l) := by
  rw [diff]
  split_ifs with h
  · exact (L.exists_diff j l W h.1 h.2).choose_spec
  · exact absurd ⟨hj, hl⟩ h

lemma res_diff {j l : X} {W W' : Opens X} (hW : W' ≤ W) (hj : W ≤ L.V j) (hl : W ≤ L.V l) :
    res S.X₁ hW (L.diff j l W) = L.diff j l W' := by
  apply injective_f_app L.hS
  rw [res_naturality, L.f_diff hj hl, L.f_diff (hW.trans hj) (hW.trans hl),
    res_sub, res_res, res_res]

lemma diff_sub_diff {j l l' : X} {W : Opens X} (hj : W ≤ L.V j) (hl : W ≤ L.V l)
    (hl' : W ≤ L.V l') :
    L.diff j l W - L.diff j l' W = L.diff l' l W := by
  apply injective_f_app L.hS
  rw [map_sub, L.f_diff hj hl, L.f_diff hj hl', L.f_diff hl' hl]
  abel

/-- The corrected lift over `W`: the lift of index `l`, corrected by the images under the
endomorphisms of indices in `T` of the differences with the other lifts. -/
def val (W : Opens X) (l : X) (hl : W ≤ L.V l) (T : Finset X) :
    ToType (S.X₂.obj.obj (op W)) :=
  res S.X₂ hl (L.τ l) + S.f.hom.app (op W) (∑ j ∈ T, (L.η j).hom.app (op W) (L.diff j l W))

lemma res_val {W W' : Opens X} (hW : W' ≤ W) {l : X} (hl : W ≤ L.V l) {T : Finset X}
    (hT : ∀ j ∈ T, W ≤ L.V j) :
    res S.X₂ hW (L.val W l hl T) = L.val W' l (hW.trans hl) T := by
  rw [val, val, res_add, res_res, ← res_naturality]
  congr 2
  simp only [res, map_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  have h := res_naturality (L.η j) hW (L.diff j l W)
  simp only [res] at h
  rw [← h]
  exact congrArg _ (L.res_diff hW (hT j hj) hl)

open Classical in
lemma val_union {W : Opens X} {l : X} (hl : W ≤ L.V l) {T T' : Finset X}
    (h : ∀ j ∈ T', j ∉ T → VanishesOn (L.η j) W) :
    L.val W l hl (T ∪ T') = L.val W l hl T := by
  rw [val, val, ← Finset.union_sdiff_self_eq_union, Finset.sum_union Finset.disjoint_sdiff]
  congr 2
  rw [add_eq_left]
  refine Finset.sum_eq_zero fun j hj => ?_
  rw [Finset.mem_sdiff] at hj
  exact h j hj.1 hj.2 W le_rfl _

lemma val_eq {W : Opens X} {l l' : X} (hl : W ≤ L.V l) (hl' : W ≤ L.V l') {T : Finset X}
    (hT : ∀ j ∈ T, W ≤ L.V j) (hsum : VanishesOn ((∑ j ∈ T, L.η j) - 𝟙 S.X₁) W) :
    L.val W l hl T = L.val W l' hl' T := by
  have h1 : ∑ j ∈ T, (L.η j).hom.app (op W) (L.diff j l W) -
      ∑ j ∈ T, (L.η j).hom.app (op W) (L.diff j l' W) = L.diff l' l W := by
    rw [← Finset.sum_sub_distrib]
    have h2 : ∀ j ∈ T, (L.η j).hom.app (op W) (L.diff j l W) -
        (L.η j).hom.app (op W) (L.diff j l' W) =
          (L.η j).hom.app (op W) (L.diff l' l W) := fun j hj => by
      rw [← map_sub, L.diff_sub_diff (hT j hj) hl hl']
    rw [Finset.sum_congr rfl h2, ← sum_app_apply]
    have h3 := hsum W le_rfl (L.diff l' l W)
    rw [sub_app_apply, sub_eq_zero] at h3
    exact h3
  rw [val, val]
  have h4 := congrArg (S.f.hom.app (op W)) h1
  rw [map_sub, L.f_diff hl' hl] at h4
  rw [← sub_eq_zero]
  calc _ = res S.X₂ hl (L.τ l) - res S.X₂ hl' (L.τ l') +
        (S.f.hom.app (op W) (∑ j ∈ T, (L.η j).hom.app (op W) (L.diff j l W)) -
          S.f.hom.app (op W) (∑ j ∈ T, (L.η j).hom.app (op W) (L.diff j l' W))) := by abel
    _ = 0 := by rw [h4]; abel

lemma g_val {W : Opens X} {l : X} (hl : W ≤ L.V l) (T : Finset X) :
    S.g.hom.app (op W) (L.val W l hl T) = res S.X₃ le_top L.s := by
  rw [val, map_add, g_f_apply, add_zero, res_naturality, L.hτ, res_res]

end LiftData

open Classical in
/-- Global sections lift along a short exact sequence of module sheaves on a paracompact space
whose first term has partitions of unity. -/
theorem surjective_global_of_hasPartitions [ParacompactSpace X]
    {S : ShortComplex (TopCat.Sheaf (ModuleCat.{u} R) X)} (hS : S.ShortExact)
    (hP : HasPartitions S.X₁) : Function.Surjective (S.g.hom.app (op ⊤)) := by
  intro s
  have hls : TopCat.Presheaf.IsLocallySurjective S.g.hom :=
    (TopCat.Sheaf.isLocallySurjective_iff_epi S.g).mpr hS.epi_g
  have hloc := (TopCat.Presheaf.isLocallySurjective_iff S.g.hom).mp hls ⊤ s
  have hloc' : ∀ x : X, ∃ (V : Opens X) (t : ToType (S.X₂.obj.obj (op V))),
      x ∈ V ∧ S.g.hom.app (op V) t = res S.X₃ le_top s := fun x => by
    obtain ⟨V, _hV, ⟨t₀, ht₀⟩, hx⟩ := hloc x (by simp)
    exact ⟨V, t₀, hx, ht₀⟩
  choose U t hxU ht using hloc'
  obtain ⟨v, hvo, hvc, hvlf, hvu⟩ := precise_refinement (fun x => (U x : Set X))
    (fun x => (U x).isOpen) (Set.eq_univ_of_forall fun y => Set.mem_iUnion.2 ⟨y, hxU y⟩)
  let V : X → Opens X := fun x => ⟨v x, hvo x⟩
  have hVU : ∀ x, V x ≤ U x := hvu
  let τ : ∀ j, ToType (S.X₂.obj.obj (op (V j))) := fun j => res S.X₂ (hVU j) (t j)
  have hτ : ∀ j, S.g.hom.app (op (V j)) (τ j) = res S.X₃ le_top s := fun j => by
    change S.g.hom.app (op (V j)) (res S.X₂ (hVU j) (t j)) = _
    rw [res_naturality, ht j, res_res]
  obtain ⟨P⟩ := hP V hvc hvlf
  let L : LiftData S := ⟨hS, s, V, τ, hτ, P.η⟩
  choose C hC hCV hCvan using P.support
  choose W0 hxW0 S0 hS0 hsum0 using P.locallyFinite
  have hl : ∀ z : X, ∃ j, z ∈ V j := fun z => by
    have : z ∈ ⋃ i, v i := hvc ▸ Set.mem_univ z
    obtain ⟨i, hi⟩ := Set.mem_iUnion.1 this
    exact ⟨i, hi⟩
  choose l hlz using hl
  let O : X → X → Opens X := fun z j =>
    if z ∈ V j then V j else ⟨(C j)ᶜ, (hC j).isOpen_compl⟩
  let W : X → Opens X := fun z => W0 z ⊓ V (l z) ⊓ (S0 z).inf (O z)
  let T : X → Finset X := fun z => (S0 z).filter (fun j => z ∈ V j)
  have hzO : ∀ z j, z ∈ O z j := fun z j => by
    by_cases h : z ∈ V j
    · simp only [O, h, ↓reduceIte]
    · simp only [O, h, ↓reduceIte]
      exact fun hzC => h (hCV j hzC)
  have hzW : ∀ z, z ∈ W z := fun z => by
    refine ⟨⟨hxW0 z, hlz z⟩, ?_⟩
    rw [Opens.coe_finset_inf, Finset.inf_set_eq_iInter]
    exact Set.mem_iInter₂.2 fun j _ => hzO z j
  have hWl : ∀ z, W z ≤ V (l z) := fun z => inf_le_left.trans inf_le_right
  have hWO : ∀ z, ∀ j ∈ S0 z, W z ≤ O z j := fun z j hj =>
    inf_le_right.trans (Finset.inf_le hj)
  have hWT : ∀ z, ∀ j ∈ T z, W z ≤ V j := fun z j hj => by
    have hj' := Finset.mem_filter.1 hj
    have h := hWO z j hj'.1
    simp only [O, hj'.2, ↓reduceIte] at h
    exact h
  have hvan : ∀ z, ∀ j, j ∉ T z → VanishesOn (P.η j) (W z) := fun z j hj => by
    by_cases hjS : j ∈ S0 z
    · have hzj : z ∉ V j := fun h => hj (Finset.mem_filter.2 ⟨hjS, h⟩)
      have h := hWO z j hjS
      simp only [O, hzj, ↓reduceIte] at h
      exact hCvan j (W z) (Set.disjoint_left.2 fun y hy hyC => h hy hyC)
    · exact (hS0 z j hjS).mono (inf_le_left.trans inf_le_left)
  have hsumT : ∀ z, VanishesOn ((∑ j ∈ T z, P.η j) - 𝟙 S.X₁) (W z) := fun z => by
    have e : (∑ j ∈ T z, P.η j) - 𝟙 S.X₁ = ((∑ j ∈ S0 z, P.η j) - 𝟙 S.X₁) -
        ∑ j ∈ (S0 z).filter (fun j => ¬ z ∈ V j), P.η j := by
      rw [← Finset.sum_filter_add_sum_filter_not (S0 z) (fun j => z ∈ V j)]
      abel
    rw [e]
    refine ((hsum0 z).mono (inf_le_left.trans inf_le_left)).sub
      (VanishesOn.sum fun j hj => hvan z j ?_)
    intro hjT
    exact (Finset.mem_filter.1 hj).2 (Finset.mem_filter.1 hjT).2
  let w : ∀ z, ToType (S.X₂.obj.obj (op (W z))) := fun z => L.val (W z) (l z) (hWl z) (T z)
  have hcompat : TopCat.Presheaf.IsCompatible S.X₂.obj W w := fun z z' => by
    change res S.X₂ inf_le_left (w z) = res S.X₂ inf_le_right (w z')
    have hT1 : ∀ j ∈ T z ∪ T z', W z ⊓ W z' ≤ V j := fun j hj => by
      rcases Finset.mem_union.1 hj with hj | hj
      · exact inf_le_left.trans (hWT z j hj)
      · exact inf_le_right.trans (hWT z' j hj)
    have hsum1 : VanishesOn ((∑ j ∈ T z ∪ T z', P.η j) - 𝟙 S.X₁) (W z ⊓ W z') := by
      rw [← Finset.union_sdiff_self_eq_union, Finset.sum_union Finset.disjoint_sdiff]
      have e : (∑ j ∈ T z, P.η j) + (∑ j ∈ T z' \ T z, P.η j) - 𝟙 S.X₁ =
          ((∑ j ∈ T z, P.η j) - 𝟙 S.X₁) + ∑ j ∈ T z' \ T z, P.η j := by abel
      rw [e]
      refine ((hsumT z).mono inf_le_left).add (VanishesOn.sum fun j hj => ?_)
      exact (hvan z j (Finset.mem_sdiff.1 hj).2).mono inf_le_left
    rw [L.res_val inf_le_left (hWl z) (hWT z), L.res_val inf_le_right (hWl z') (hWT z')]
    rw [← L.val_union _ (T := T z) (T' := T z')
      (fun j _ hj => (hvan z j hj).mono inf_le_left)]
    rw [← L.val_union _ (T := T z') (T' := T z)
      (fun j _ hj => (hvan z' j hj).mono inf_le_right), Finset.union_comm (T z') (T z)]
    exact L.val_eq _ _ hT1 hsum1
  have hcover : (⊤ : Opens X) ≤ iSup W := fun y _ => Opens.mem_iSup.2 ⟨y, hzW y⟩
  obtain ⟨u, hu, -⟩ := TopCat.Sheaf.existsUnique_gluing' S.X₂ W ⊤
    (fun z => homOfLE le_top) hcover w hcompat
  refine ⟨u, TopCat.Sheaf.eq_of_locally_eq' S.X₃ W ⊤ (fun z => homOfLE le_top) hcover _ _
    fun z => ?_⟩
  change res S.X₃ le_top (S.g.hom.app (op ⊤) u) = res S.X₃ le_top s
  rw [← res_naturality]
  change S.g.hom.app _ (S.X₂.obj.map (homOfLE le_top).op u) = _
  rw [hu z]
  exact L.g_val (hWl z) (T z)

end Lifting

end Langlands.Cohomology.SheafPartition
