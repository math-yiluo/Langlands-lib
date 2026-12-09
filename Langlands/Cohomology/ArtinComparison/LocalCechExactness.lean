import Mathlib.Algebra.Category.Grp.Basic
import Mathlib.Topology.Sheaves.Presheaf
import Mathlib.Order.Fin.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Module.Pi
import Mathlib.Algebra.BigOperators.GroupWithZero.Action
import Mathlib.Algebra.Category.Grp.Preadditive
import Mathlib.CategoryTheory.Preadditive.FunctorCategory
import Mathlib.CategoryTheory.Sites.LocallySurjective
import Mathlib.CategoryTheory.Sites.Spaces
import Mathlib.Topology.Sheaves.SheafCondition.UniqueGluing
import Mathlib.Algebra.Category.Grp.Limits

/-! # Čech cochains of a fixed cover over the preimages of opens of a base -/

noncomputable section

open CategoryTheory Opposite TopologicalSpace

namespace Langlands.Cohomology.ArtinComparison

universe u v w

variable {X : TopCat.{u}} {ι : Type w} [LinearOrder ι]

/-- The open where `Z` meets the members `U (σ 0), …, U (σ q)` of the family `U`. -/
def cechOpen (U : ι → Opens X) (Z : Opens X) {q : ℕ} (σ : Fin (q + 1) ↪o ι) : Opens X :=
  (⨅ t, U (σ t)) ⊓ Z

/-- The `j`-th face of a strictly increasing tuple: the tuple with its `j`-th entry deleted. -/
def cechFace {q : ℕ} (σ : Fin (q + 2) ↪o ι) (j : Fin (q + 2)) : Fin (q + 1) ↪o ι :=
  (Fin.succAboveOrderEmb j).trans σ

@[simp]
theorem cechFace_apply {q : ℕ} (σ : Fin (q + 2) ↪o ι) (j : Fin (q + 2)) (t : Fin (q + 1)) :
    cechFace σ j t = σ (j.succAbove t) := rfl

theorem cechOpen_le_face (U : ι → Opens X) (Z : Opens X) {q : ℕ} (σ : Fin (q + 2) ↪o ι)
    (j : Fin (q + 2)) : cechOpen U Z σ ≤ cechOpen U Z (cechFace σ j) :=
  inf_le_inf_right _ (le_iInf fun t => iInf_le (fun s => U (σ s)) (j.succAbove t))

theorem cechOpen_le (U : ι → Opens X) (Z : Opens X) {q : ℕ} (σ : Fin (q + 1) ↪o ι) :
    cechOpen U Z σ ≤ Z :=
  inf_le_right

theorem cechOpen_mono (U : ι → Opens X) {Z Z' : Opens X} (h : Z' ≤ Z) {q : ℕ}
    (σ : Fin (q + 1) ↪o ι) : cechOpen U Z' σ ≤ cechOpen U Z σ :=
  inf_le_inf_left _ h

variable (P : (Opens X)ᵒᵖ ⥤ AddCommGrpCat.{v})

/-- Restriction of sections of an abelian presheaf along `W' ≤ W`, as an additive map. -/
abbrev presheafRes {W W' : Opens X} (h : W' ≤ W) : P.obj (op W) →+ P.obj (op W') :=
  (P.map (homOfLE h).op).hom

/-- Restriction is functorial. -/
theorem presheafRes_presheafRes {W W' W'' : Opens X} (h : W' ≤ W) (h' : W'' ≤ W')
    (x : P.obj (op W)) :
    presheafRes P h' (presheafRes P h x) = presheafRes P (h'.trans h) x := by
  change (P.map (homOfLE h).op ≫ P.map (homOfLE h').op).hom x = _
  rw [← P.map_comp]
  rfl

/-- The Čech `q`-cochains of `P` for the family `U`, cut down to `Z`: a section of `P` over
`cechOpen U Z σ` for each strictly increasing `σ : Fin (q + 1) ↪o ι`. -/
abbrev CechCochain (U : ι → Opens X) (Z : Opens X) (q : ℕ) : Type (max v w) :=
  ∀ σ : Fin (q + 1) ↪o ι, P.obj (op (cechOpen U Z σ))

/-- Restricting the components of a cochain at two equal tuples to a common open gives the
same section. -/
theorem presheafRes_cochain_congr {U : ι → Opens X} {Z : Opens X} {q : ℕ}
    (c : CechCochain P U Z q) {τ τ' : Fin (q + 1) ↪o ι} (e : τ = τ') {W : Opens X}
    (h : W ≤ cechOpen U Z τ) (h' : W ≤ cechOpen U Z τ') :
    presheafRes P h (c τ) = presheafRes P h' (c τ') := by
  subst e
  rfl

/-- The Čech differential: `(δ c)(σ) = ∑ⱼ (-1)ʲ c(σ with its j-th entry deleted)`, each term
restricted to `cechOpen U Z σ`. -/
def cechDiff (U : ι → Opens X) (Z : Opens X) (q : ℕ) :
    CechCochain P U Z q →+ CechCochain P U Z (q + 1) where
  toFun c σ := ∑ j : Fin (q + 2),
    ((-1 : ℤ) ^ (j : ℕ)) • presheafRes P (cechOpen_le_face U Z σ j) (c (cechFace σ j))
  map_zero' := by
    funext σ
    simp
  map_add' c c' := by
    funext σ
    simp only [Pi.add_apply, map_add, zsmul_add, Finset.sum_add_distrib]

theorem cechDiff_apply (U : ι → Opens X) (Z : Opens X) (q : ℕ) (c : CechCochain P U Z q)
    (σ : Fin (q + 2) ↪o ι) :
    cechDiff P U Z q c σ = ∑ j : Fin (q + 2),
      ((-1 : ℤ) ^ (j : ℕ)) • presheafRes P (cechOpen_le_face U Z σ j) (c (cechFace σ j)) :=
  rfl

/-- The simplicial identity `δ_{j+1} ∘ δ_i = δ_i ∘ δ_j` (`i ≤ j`) for the face maps of
`Fin`. -/
theorem succAbove_succAbove_of_le {q : ℕ} (i : Fin (q + 3)) (j : Fin (q + 2))
    (h : (i : ℕ) ≤ j) (t : Fin (q + 1)) :
    i.succAbove (j.succAbove t) =
      j.succ.succAbove ((i.castLT (lt_of_le_of_lt h j.is_lt)).succAbove t) := by
  ext
  simp only [Fin.succAbove, Fin.lt_def, Fin.val_castSucc, Fin.val_succ, Fin.val_castLT]
  split_ifs <;> simp_all <;> omega

theorem cechFace_cechFace_of_le {q : ℕ} (σ : Fin (q + 3) ↪o ι) (i : Fin (q + 3))
    (j : Fin (q + 2)) (h : (i : ℕ) ≤ j) :
    cechFace (cechFace σ i) j =
      cechFace (cechFace σ j.succ) (i.castLT (lt_of_le_of_lt h j.is_lt)) := by
  ext t
  simp [succAbove_succAbove_of_le i j h t]

/-- The Čech differential squares to zero. -/
theorem cechDiff_cechDiff (U : ι → Opens X) (Z : Opens X) (q : ℕ) (c : CechCochain P U Z q) :
    cechDiff P U Z (q + 1) (cechDiff P U Z q c) = 0 := by
  funext σ
  simp only [cechDiff_apply, map_sum, map_zsmul, presheafRes_presheafRes, Finset.smul_sum,
    smul_smul, ← pow_add]
  rw [← Finset.sum_product']
  let S : Finset (Fin (q + 3) × Fin (q + 2)) := {ij | (ij.1 : ℕ) ≤ ij.2}
  rw [Finset.univ_product_univ, ← Finset.sum_add_sum_compl S, Pi.zero_apply,
    ← eq_neg_iff_add_eq_zero, ← Finset.sum_neg_distrib]
  refine Finset.sum_bij (fun ij hij => (ij.2.succ, ij.1.castLT
    (lt_of_le_of_lt (Finset.mem_filter.mp hij).2 ij.2.is_lt))) ?_ ?_ ?_ ?_
  · rintro ⟨i, j⟩ hij
    simp only [S, Finset.compl_filter, Finset.mem_filter_univ, Fin.val_succ,
      Fin.val_castLT] at hij ⊢
    omega
  · rintro ⟨i, j⟩ hij ⟨i', j'⟩ hij' e
    simp only [Prod.mk.injEq] at e
    obtain ⟨e1, e2⟩ := e
    have e2' := congrArg Fin.val e2
    simp only [Fin.val_castLT] at e2'
    rw [Prod.mk.injEq]
    exact ⟨Fin.ext e2', Fin.succ_injective _ e1⟩
  · rintro ⟨i', j'⟩ hij'
    simp only [S, Finset.compl_filter, Finset.mem_filter_univ, not_le] at hij'
    have hi' : i' ≠ 0 := by
      rintro rfl
      simp at hij'
    refine ⟨(j'.castSucc, i'.pred hi'), ?_, ?_⟩
    · simp only [S, Finset.mem_filter_univ, Fin.val_castSucc, Fin.val_pred]
      omega
    · simp
  · rintro ⟨i, j⟩ hij
    have hij2 : (i : ℕ) ≤ j := (Finset.mem_filter.mp hij).2
    dsimp only
    rw [← neg_smul]
    congr 1
    · rw [Fin.val_succ, Fin.val_castLT, show (j : ℕ) + 1 + i = (i + j) + 1 by omega, pow_succ]
      simp
    · exact presheafRes_cochain_congr P c (cechFace_cechFace_of_le σ i j hij2) _ _

/-- Restriction of Čech cochains from `Z` to a smaller open `Z'`. -/
def cechRes (U : ι → Opens X) {Z Z' : Opens X} (h : Z' ≤ Z) (q : ℕ) :
    CechCochain P U Z q →+ CechCochain P U Z' q where
  toFun c σ := presheafRes P (cechOpen_mono U h σ) (c σ)
  map_zero' := by
    funext σ
    simp
  map_add' c c' := by
    funext σ
    simp

theorem cechRes_apply (U : ι → Opens X) {Z Z' : Opens X} (h : Z' ≤ Z) (q : ℕ)
    (c : CechCochain P U Z q) (σ : Fin (q + 1) ↪o ι) :
    cechRes P U h q c σ = presheafRes P (cechOpen_mono U h σ) (c σ) :=
  rfl

/-- Restriction to smaller opens commutes with the Čech differential. -/
theorem cechRes_cechDiff (U : ι → Opens X) {Z Z' : Opens X} (h : Z' ≤ Z) (q : ℕ)
    (c : CechCochain P U Z q) :
    cechRes P U h (q + 1) (cechDiff P U Z q c) = cechDiff P U Z' q (cechRes P U h q c) := by
  funext σ
  simp only [cechRes_apply, cechDiff_apply, map_sum, map_zsmul, presheafRes_presheafRes]

/-- Restricting twice is restricting once. -/
theorem cechRes_cechRes (U : ι → Opens X) {Z Z' Z'' : Opens X} (h : Z' ≤ Z) (h' : Z'' ≤ Z')
    (q : ℕ) (c : CechCochain P U Z q) :
    cechRes P U h' q (cechRes P U h q c) = cechRes P U (h'.trans h) q c := by
  funext σ
  simp only [cechRes_apply, presheafRes_presheafRes]

/-- Preimages of opens are monotone. -/
theorem preimage_mono {B : TopCat.{u}} (f : X ⟶ B) {V V' : Opens B} (h : V' ≤ V) :
    (Opens.map f).obj V' ≤ (Opens.map f).obj V :=
  fun _ hx => h hx

/-- Local exactness, relative to `f : X ⟶ B`, of the Čech complexes of `P` for the family `U`
in degree `q + 1` (the parameter `q` refers to Čech degree `q + 1`): for every open `V` of `B`, every point `b ∈ V` and every Čech cocycle of
degree `q + 1` over `f⁻¹(V)`, there is an open `V' ⊆ V` containing `b` over whose preimage the
restricted cocycle is the differential of a cochain of degree `q`. -/
def IsLocallyCechExact {B : TopCat.{u}} (f : X ⟶ B) (U : ι → Opens X) (q : ℕ) : Prop :=
  ∀ (b : B) (V : Opens B), b ∈ V →
    ∀ c : CechCochain P U ((Opens.map f).obj V) (q + 1), cechDiff P U _ (q + 1) c = 0 →
      ∃ (V' : Opens B) (h : V' ≤ V), b ∈ V' ∧
        ∃ e : CechCochain P U ((Opens.map f).obj V') q,
          cechDiff P U _ q e = cechRes P U (preimage_mono f h) (q + 1) c

/-- The functor `V ↦ W ⊓ f⁻¹(V)` from the opens of `B` to the opens of `X`. -/
@[simps]
def interPreimage {B : TopCat.{u}} (f : X ⟶ B) (W : Opens X) : Opens B ⥤ Opens X where
  obj V := W ⊓ (Opens.map f).obj V
  map h := homOfLE (inf_le_inf_left W (preimage_mono f (leOfHom h)))

/-! ### Morphisms of presheaves -/

variable {P}

/-- Naturality of a morphism of presheaves, read on sections. -/
theorem presheafRes_app {P' : (Opens X)ᵒᵖ ⥤ AddCommGrpCat.{v}} (φ : P ⟶ P') {W W' : Opens X}
    (h : W' ≤ W) (x : P.obj (op W)) :
    (φ.app (op W')).hom (presheafRes P h x) = presheafRes P' h ((φ.app (op W)).hom x) := by
  change (P.map (homOfLE h).op ≫ φ.app (op W')).hom x =
    (φ.app (op W) ≫ P'.map (homOfLE h).op).hom x
  rw [φ.naturality]

/-- The map of Čech cochains induced by a morphism of presheaves. -/
def cechMap {P' : (Opens X)ᵒᵖ ⥤ AddCommGrpCat.{v}} (φ : P ⟶ P') (U : ι → Opens X)
    (Z : Opens X) (q : ℕ) : CechCochain P U Z q →+ CechCochain P' U Z q where
  toFun c σ := (φ.app _).hom (c σ)
  map_zero' := by
    funext σ
    simp
  map_add' c c' := by
    funext σ
    simp

theorem cechMap_apply {P' : (Opens X)ᵒᵖ ⥤ AddCommGrpCat.{v}} (φ : P ⟶ P') (U : ι → Opens X)
    (Z : Opens X) (q : ℕ) (c : CechCochain P U Z q) (σ : Fin (q + 1) ↪o ι) :
    cechMap φ U Z q c σ = (φ.app _).hom (c σ) :=
  rfl

/-- Morphisms of presheaves commute with the Čech differential. -/
theorem cechMap_cechDiff {P' : (Opens X)ᵒᵖ ⥤ AddCommGrpCat.{v}} (φ : P ⟶ P')
    (U : ι → Opens X) (Z : Opens X) (q : ℕ) (c : CechCochain P U Z q) :
    cechMap φ U Z (q + 1) (cechDiff P U Z q c) = cechDiff P' U Z q (cechMap φ U Z q c) := by
  funext σ
  simp only [cechMap_apply, cechDiff_apply, map_sum, map_zsmul, presheafRes_app]

/-- Morphisms of presheaves commute with restriction of cochains. -/
theorem cechMap_cechRes {P' : (Opens X)ᵒᵖ ⥤ AddCommGrpCat.{v}} (φ : P ⟶ P')
    (U : ι → Opens X) {Z Z' : Opens X} (h : Z' ≤ Z) (q : ℕ) (c : CechCochain P U Z q) :
    cechMap φ U Z' q (cechRes P U h q c) = cechRes P' U h q (cechMap φ U Z q c) := by
  funext σ
  simp only [cechMap_apply, cechRes_apply, presheafRes_app]

theorem cechMap_comp {P' P'' : (Opens X)ᵒᵖ ⥤ AddCommGrpCat.{v}} (φ : P ⟶ P') (ψ : P' ⟶ P'')
    (U : ι → Opens X) (Z : Opens X) (q : ℕ) (c : CechCochain P U Z q) :
    cechMap ψ U Z q (cechMap φ U Z q c) = cechMap (φ ≫ ψ) U Z q c :=
  rfl

theorem cechMap_id (U : ι → Opens X) (Z : Opens X) (q : ℕ) (c : CechCochain P U Z q) :
    cechMap (𝟙 P) U Z q c = c :=
  rfl

theorem cechMap_zero {P' : (Opens X)ᵒᵖ ⥤ AddCommGrpCat.{v}} (U : ι → Opens X) (Z : Opens X)
    (q : ℕ) (c : CechCochain P U Z q) : cechMap (0 : P ⟶ P') U Z q c = 0 := by
  funext σ
  rfl

theorem cechMap_add {P' : (Opens X)ᵒᵖ ⥤ AddCommGrpCat.{v}} (φ ψ : P ⟶ P') (U : ι → Opens X)
    (Z : Opens X) (q : ℕ) (c : CechCochain P U Z q) :
    cechMap (φ + ψ) U Z q c = cechMap φ U Z q c + cechMap ψ U Z q c := by
  funext σ
  rfl

theorem cechMap_sum {P' : (Opens X)ᵒᵖ ⥤ AddCommGrpCat.{v}} {J : Type*} (s : Finset J)
    (φ : J → (P ⟶ P')) (U : ι → Opens X) (Z : Opens X) (q : ℕ) (c : CechCochain P U Z q) :
    cechMap (∑ j ∈ s, φ j) U Z q c = ∑ j ∈ s, cechMap (φ j) U Z q c := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty, cechMap_zero]
  | insert j s hj ih => rw [Finset.sum_insert hj, Finset.sum_insert hj, cechMap_add, ih]

/-! ### Local exactness: closure properties -/

/-- Local lifting of Čech cochains of degree `q` along `β`, relative to `f : X ⟶ B`: every
cochain over `f⁻¹(V)` is, near any point of `V`, the image of a cochain. -/
def CechLiftsLocally {P' : (Opens X)ᵒᵖ ⥤ AddCommGrpCat.{v}} (β : P ⟶ P') {B : TopCat.{u}}
    (f : X ⟶ B) (U : ι → Opens X) (q : ℕ) : Prop :=
  ∀ (b : B) (V : Opens B), b ∈ V → ∀ c : CechCochain P' U ((Opens.map f).obj V) q,
    ∃ (V' : Opens B) (h : V' ≤ V), b ∈ V' ∧ ∃ e : CechCochain P U ((Opens.map f).obj V') q,
      cechMap β U _ q e = cechRes P' U (preimage_mono f h) q c

/-- Finitely many open neighbourhoods of a point have a common open neighbourhood inside a given
one. -/
theorem exists_opens_le_of_finite {B : TopCat.{u}} {J : Type*} [Finite J] {b : B} {V : Opens B}
    (hb : b ∈ V) (V' : J → Opens B) (hb' : ∀ j, b ∈ V' j) :
    ∃ V'' : Opens B, V'' ≤ V ∧ b ∈ V'' ∧ ∀ j, V'' ≤ V' j := by
  refine ⟨V ⊓ ⟨⋂ j, (V' j : Set B), isOpen_iInter_of_finite fun j => (V' j).isOpen⟩, inf_le_left,
    ⟨hb, Set.mem_iInter.2 hb'⟩, fun j => inf_le_right.trans ?_⟩
  intro x hx
  exact Set.mem_iInter.1 hx j

/-- **The dévissage step.** Let `P₁ ⟶ P₂ ⟶ P₃` be left exact on sections. If cochains of degree
`m + 1` lift locally along `P₂ ⟶ P₃`, then local exactness of `P₁` with parameter `m + 1` (Čech
degree `m + 2`) and of `P₂` with parameter `m` (Čech degree `m + 1`) give local exactness of `P₃`
with parameter `m` (Čech degree `m + 1`). -/
theorem isLocallyCechExact_of_exact {P₁ P₂ P₃ : (Opens X)ᵒᵖ ⥤ AddCommGrpCat.{v}}
    (α : P₁ ⟶ P₂) (β : P₂ ⟶ P₃) (hαβ : α ≫ β = 0)
    (hα : ∀ W, Function.Injective (α.app W).hom)
    (hex : ∀ W (y : P₂.obj W), (β.app W).hom y = 0 → ∃ x, (α.app W).hom x = y)
    {B : TopCat.{u}} (f : X ⟶ B) (U : ι → Opens X) (m : ℕ)
    (hlift : CechLiftsLocally β f U (m + 1))
    (h₁ : IsLocallyCechExact P₁ f U (m + 1)) (h₂ : IsLocallyCechExact P₂ f U m) :
    IsLocallyCechExact P₃ f U m := by
  intro b V hb c hc
  obtain ⟨V₁, hV₁, hb₁, e₁, he₁⟩ := hlift b V hb c
  have hβ : cechMap β U _ (m + 1 + 1) (cechDiff P₂ U _ (m + 1) e₁) = 0 := by
    rw [cechMap_cechDiff, he₁, ← cechRes_cechDiff, hc, map_zero]
  choose a ha using fun σ => hex _ _ (congrFun hβ σ)
  have haα : cechMap α U _ (m + 1 + 1) a = cechDiff P₂ U _ (m + 1) e₁ := funext ha
  have hca : cechDiff P₁ U _ (m + 1 + 1) a = 0 := by
    have h0 : cechMap α U _ (m + 1 + 1 + 1) (cechDiff P₁ U _ (m + 1 + 1) a) = 0 := by
      rw [cechMap_cechDiff, haα, cechDiff_cechDiff]
    funext σ
    apply hα
    rw [Pi.zero_apply, map_zero]
    exact congrFun h0 σ
  obtain ⟨V₂, hV₂, hb₂, a', ha'⟩ := h₁ b V₁ hb₁ a hca
  have hcg : cechDiff P₂ U _ (m + 1) (cechRes P₂ U (preimage_mono f hV₂) (m + 1) e₁ -
      cechMap α U _ (m + 1) a') = 0 := by
    rw [map_sub, ← cechRes_cechDiff, ← cechMap_cechDiff, ha', ← haα, cechMap_cechRes, sub_self]
  obtain ⟨V₃, hV₃, hb₃, e₃, he₃⟩ := h₂ b V₂ hb₂ _ hcg
  refine ⟨V₃, hV₃.trans (hV₂.trans hV₁), hb₃, cechMap β U _ m e₃, ?_⟩
  rw [← cechMap_cechDiff, he₃, map_sub, map_sub, ← cechMap_cechRes α, cechMap_comp α β, hαβ,
    cechMap_zero, sub_zero, cechRes_cechRes, cechMap_cechRes, he₁, cechRes_cechRes]

/-- **Finite retracts.** If `P` is a retract of a finite family `Q` through `∑ⱼ pⱼ ≫ iⱼ = 𝟙`, local
exactness of every `Q j` gives that of `P`. -/
theorem isLocallyCechExact_of_retract {J : Type*} [Fintype J]
    {Q : J → (Opens X)ᵒᵖ ⥤ AddCommGrpCat.{v}} (p : ∀ j, P ⟶ Q j) (i : ∀ j, Q j ⟶ P)
    (hpi : ∑ j, p j ≫ i j = 𝟙 P) {B : TopCat.{u}} (f : X ⟶ B) (U : ι → Opens X) (q : ℕ)
    (hQ : ∀ j, IsLocallyCechExact (Q j) f U q) : IsLocallyCechExact P f U q := by
  intro b V hb c hc
  have hcj : ∀ j, cechDiff (Q j) U _ (q + 1) (cechMap (p j) U _ (q + 1) c) = 0 := fun j => by
    rw [← cechMap_cechDiff, hc, map_zero]
  choose V' hV' hbV' e he using fun j => hQ j b V hb _ (hcj j)
  obtain ⟨V'', hV''V, hb'', hV''⟩ := exists_opens_le_of_finite hb V' hbV'
  refine ⟨V'', hV''V, hb'', ∑ j, cechMap (i j) U _ q
    (cechRes (Q j) U (preimage_mono f (hV'' j)) q (e j)), ?_⟩
  rw [map_sum]
  calc ∑ j, cechDiff P U _ q (cechMap (i j) U _ q
          (cechRes (Q j) U (preimage_mono f (hV'' j)) q (e j)))
      = ∑ j, cechMap (p j ≫ i j) U _ (q + 1)
          (cechRes P U (preimage_mono f hV''V) (q + 1) c) := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [← cechMap_cechDiff, ← cechRes_cechDiff, he j, cechRes_cechRes, ← cechMap_comp,
          ← cechMap_cechRes]
    _ = cechRes P U (preimage_mono f hV''V) (q + 1) c := by
        rw [← cechMap_sum, hpi, cechMap_id]

/-- Local exactness is invariant under isomorphism of presheaves. -/
theorem isLocallyCechExact_of_iso {P' : (Opens X)ᵒᵖ ⥤ AddCommGrpCat.{v}} (e : P ≅ P')
    {B : TopCat.{u}} (f : X ⟶ B) (U : ι → Opens X) (q : ℕ)
    (h : IsLocallyCechExact P f U q) : IsLocallyCechExact P' f U q :=
  isLocallyCechExact_of_retract (J := Unit) (Q := fun _ => P) (fun _ => e.inv) (fun _ => e.hom)
    (by simp) f U q fun _ => h

/-- When there are no strictly increasing tuples of length `q + 2`, so no Čech cochains of degree
`q + 1`, every presheaf is locally Čech exact with parameter `q`. -/
theorem isLocallyCechExact_of_isEmpty {B : TopCat.{u}} (f : X ⟶ B) (U : ι → Opens X) (q : ℕ)
    [IsEmpty (Fin (q + 2) ↪o ι)] : IsLocallyCechExact P f U q :=
  fun _ V hb _ _ => ⟨V, le_rfl, hb, 0, funext fun σ => isEmptyElim σ⟩

/-- There is no strictly increasing tuple of length `q + 2` in `Fin (n + 1)` when `n ≤ q`. -/
theorem isEmpty_orderEmbedding_fin {n q : ℕ} (h : n ≤ q) : IsEmpty (Fin (q + 2) ↪o Fin (n + 1)) :=
  ⟨fun σ => by
    have := Fintype.card_le_of_embedding σ.toEmbedding
    simp only [Fintype.card_fin] at this
    omega⟩

/-- Local surjectivity of `β` over each of the opens `U (σ 0) ⊓ ⋯ ⊓ U (σ q)`, as presheaves on
`B` through `V ↦ U (σ 0) ⊓ ⋯ ⊓ U (σ q) ⊓ f⁻¹(V)`, gives local lifting of Čech cochains of
degree `q`. -/
theorem cechLiftsLocally_of_isLocallySurjective [Finite ι]
    {P' : (Opens X)ᵒᵖ ⥤ AddCommGrpCat.{v}} (β : P ⟶ P') {B : TopCat.{u}} (f : X ⟶ B)
    (U : ι → Opens X) (q : ℕ)
    (hβ : ∀ σ : Fin (q + 1) ↪o ι, Presheaf.IsLocallySurjective (Opens.grothendieckTopology B)
      (Functor.whiskerLeft (interPreimage f (⨅ t, U (σ t))).op β)) :
    CechLiftsLocally β f U q := by
  intro b V hb c
  have key : ∀ σ : Fin (q + 1) ↪o ι, ∃ (V' : Opens B) (h : V' ≤ V), b ∈ V' ∧
      ∃ t : P.obj (op (cechOpen U ((Opens.map f).obj V') σ)),
        (β.app _).hom t = presheafRes P' (cechOpen_mono U (preimage_mono f h) σ) (c σ) := by
    intro σ
    obtain ⟨V', g, ⟨t, ht⟩, hbV'⟩ := (hβ σ).imageSieve_mem (c σ) b hb
    exact ⟨V', leOfHom g, hbV', t, ht⟩
  choose V' hV' hbV' t ht using key
  have : Finite (Fin (q + 1) ↪o ι) :=
    Finite.of_injective (fun σ : Fin (q + 1) ↪o ι => (σ : Fin (q + 1) → ι))
      DFunLike.coe_injective
  obtain ⟨V'', hV''V, hb'', hV''⟩ := exists_opens_le_of_finite hb V' hbV'
  refine ⟨V'', hV''V, hb'', fun σ => presheafRes P
    (cechOpen_mono U (preimage_mono f (hV'' σ)) σ) (t σ), ?_⟩
  funext σ
  rw [cechMap_apply, presheafRes_app, ht, cechRes_apply, presheafRes_presheafRes]

/-! ### Degree zero: gluing -/

/-- The one-entry tuple `(i)`. -/
def cechSingle (i : ι) : Fin 1 ↪o ι :=
  OrderEmbedding.ofStrictMono (fun _ => i) fun a b h => absurd h (by
    rw [Subsingleton.elim a b]
    exact lt_irrefl b)

theorem eq_cechSingle (σ : Fin 1 ↪o ι) : σ = cechSingle (σ 0) := by
  ext t
  rw [Subsingleton.elim t 0]
  rfl

/-- The two-entry tuple `(i, j)` for `i < j`. -/
def cechPair {i j : ι} (h : i < j) : Fin 2 ↪o ι :=
  OrderEmbedding.ofStrictMono ![i, j] (Fin.strictMono_iff_lt_succ.2 fun t => by
    rw [Subsingleton.elim t 0]
    exact h)

theorem cechFace_cechPair_zero {i j : ι} (h : i < j) :
    cechFace (cechPair h) 0 = cechSingle j := by
  ext t
  rw [Fin.fin_one_eq_zero t]
  rfl

theorem cechFace_cechPair_one {i j : ι} (h : i < j) :
    cechFace (cechPair h) 1 = cechSingle i := by
  ext t
  rw [Fin.fin_one_eq_zero t]
  rfl

variable (P) in
/-- The augmentation: restriction of a section over `Z` to the members `U i ⊓ Z` of the cover. -/
def cechAug (U : ι → Opens X) (Z : Opens X) : P.obj (op Z) →+ CechCochain P U Z 0 where
  toFun s σ := presheafRes P (cechOpen_le U Z σ) s
  map_zero' := by
    funext σ
    exact map_zero _
  map_add' s s' := by
    funext σ
    exact map_add _ _ _

variable (P) in
theorem cechAug_apply (U : ι → Opens X) (Z : Opens X) (s : P.obj (op Z))
    (σ : Fin 1 ↪o ι) : cechAug P U Z s σ = presheafRes P (cechOpen_le U Z σ) s :=
  rfl

variable (P) in
/-- The augmentation is a cocycle. -/
theorem cechDiff_cechAug (U : ι → Opens X) (Z : Opens X) (s : P.obj (op Z)) :
    cechDiff P U Z 0 (cechAug P U Z s) = 0 := by
  funext σ
  rw [cechDiff_apply, Fin.sum_univ_two]
  simp [cechAug_apply, presheafRes_presheafRes]

theorem cechMap_cechAug {P' : (Opens X)ᵒᵖ ⥤ AddCommGrpCat.{v}} (φ : P ⟶ P') (U : ι → Opens X)
    (Z : Opens X) (s : P.obj (op Z)) :
    cechMap φ U Z 0 (cechAug P U Z s) = cechAug P' U Z ((φ.app _).hom s) := by
  funext σ
  simp only [cechMap_apply, cechAug_apply, presheafRes_app]

variable (P) in
theorem cechRes_cechAug (U : ι → Opens X) {Z Z' : Opens X} (h : Z' ≤ Z) (s : P.obj (op Z)) :
    cechRes P U h 0 (cechAug P U Z s) = cechAug P U Z' (presheafRes P h s) := by
  funext σ
  simp only [cechRes_apply, cechAug_apply, presheafRes_presheafRes]

section Sheaf

variable {P₀ : (Opens X)ᵒᵖ ⥤ AddCommGrpCat.{u}} {U : ι → Opens X}

theorem le_iSup_cechOpen_cechSingle (hU : ⨆ i, U i = ⊤) (Z : Opens X) :
    Z ≤ ⨆ i, cechOpen U Z (cechSingle i) :=
  calc Z = (⨆ i, U i) ⊓ Z := by rw [hU, top_inf_eq]
    _ = ⨆ i, U i ⊓ Z := iSup_inf_eq _ _
    _ ≤ ⨆ i, cechOpen U Z (cechSingle i) :=
      iSup_mono fun _ => inf_le_inf_right _ (le_iInf fun _ => le_rfl)

/-- For a sheaf and a cover, the augmentation is injective. -/
theorem eq_of_cechAug_eq (hP : TopCat.Presheaf.IsSheaf P₀) (hU : ⨆ i, U i = ⊤) (Z : Opens X)
    (s s' : P₀.obj (op Z)) (h : cechAug P₀ U Z s = cechAug P₀ U Z s') : s = s' :=
  TopCat.Sheaf.eq_of_locally_eq' ⟨P₀, hP⟩ (fun i => cechOpen U Z (cechSingle i)) Z
    (fun _ => homOfLE inf_le_right) (le_iSup_cechOpen_cechSingle hU Z) s s'
    fun i => congrFun h (cechSingle i)

/-- For a sheaf and a cover, every Čech `0`-cocycle is the augmentation of a section. -/
theorem exists_cechAug_eq (hP : TopCat.Presheaf.IsSheaf P₀) (hU : ⨆ i, U i = ⊤) (Z : Opens X)
    (e : CechCochain P₀ U Z 0) (he : cechDiff P₀ U Z 0 e = 0) :
    ∃ s, cechAug P₀ U Z s = e := by
  let V : ι → Opens X := fun i => cechOpen U Z (cechSingle i)
  have hi : ∀ {i j : ι} (h : i < j), cechOpen U Z (cechPair h) ≤ V i := fun _ =>
    inf_le_inf_right _ (le_iInf fun _ => iInf_le _ 0)
  have hj : ∀ {i j : ι} (h : i < j), cechOpen U Z (cechPair h) ≤ V j := fun _ =>
    inf_le_inf_right _ (le_iInf fun _ => iInf_le _ 1)
  have key : ∀ {i j : ι} (h : i < j),
      presheafRes P₀ (hi h) (e (cechSingle i)) = presheafRes P₀ (hj h) (e (cechSingle j)) := by
    intro i j h
    have h0 := congrFun he (cechPair h)
    rw [cechDiff_apply, Fin.sum_univ_two] at h0
    simp only [Fin.val_zero, Fin.val_one, pow_zero, pow_one, one_smul, neg_smul,
      Pi.zero_apply] at h0
    rw [presheafRes_cochain_congr P₀ e (cechFace_cechPair_zero h).symm,
      presheafRes_cochain_congr P₀ e (cechFace_cechPair_one h).symm]
    exact (eq_of_add_neg_eq_zero h0).symm
  have hle : ∀ {i j : ι} (h : i < j), V i ⊓ V j ≤ cechOpen U Z (cechPair h) := by
    intro i j h
    refine le_inf (le_iInf fun t => ?_) (inf_le_left.trans inf_le_right)
    fin_cases t
    · exact inf_le_left.trans (inf_le_left.trans (iInf_le _ 0))
    · exact inf_le_right.trans (inf_le_left.trans (iInf_le _ 0))
  have hcompat : TopCat.Presheaf.IsCompatible P₀ V (fun i => e (cechSingle i)) := by
    intro i j
    change presheafRes P₀ inf_le_left (e (cechSingle i)) =
      presheafRes P₀ inf_le_right (e (cechSingle j))
    rcases lt_trichotomy i j with h | rfl | h
    · calc presheafRes P₀ inf_le_left (e (cechSingle i))
          = presheafRes P₀ (hle h) (presheafRes P₀ (hi h) (e (cechSingle i))) :=
            (presheafRes_presheafRes P₀ (hi h) (hle h) _).symm
        _ = presheafRes P₀ (hle h) (presheafRes P₀ (hj h) (e (cechSingle j))) := by
            rw [key h]
        _ = presheafRes P₀ inf_le_right (e (cechSingle j)) :=
            presheafRes_presheafRes P₀ (hj h) (hle h) _
    · rfl
    · have hle' : V i ⊓ V j ≤ cechOpen U Z (cechPair h) := inf_comm (V i) (V j) ▸ hle h
      calc presheafRes P₀ inf_le_left (e (cechSingle i))
          = presheafRes P₀ hle' (presheafRes P₀ (hj h) (e (cechSingle i))) :=
            (presheafRes_presheafRes P₀ (hj h) hle' _).symm
        _ = presheafRes P₀ hle' (presheafRes P₀ (hi h) (e (cechSingle j))) := by
            rw [key h]
        _ = presheafRes P₀ inf_le_right (e (cechSingle j)) :=
            presheafRes_presheafRes P₀ (hi h) hle' _
  obtain ⟨s, hs, -⟩ := TopCat.Sheaf.existsUnique_gluing' ⟨P₀, hP⟩ V Z
    (fun _ => homOfLE inf_le_right) (le_iSup_cechOpen_cechSingle hU Z) _ hcompat
  refine ⟨s, funext fun σ => ?_⟩
  obtain ⟨i, rfl⟩ : ∃ i, σ = cechSingle i := ⟨σ 0, eq_cechSingle σ⟩
  exact hs i

/-- **The degree-zero step.** If `P₁ ⟶ P₂ ⟶ P₃` is left exact on sections, `P₂` and `P₃` are
sheaves, `U` covers `X`, cochains of degree `0` lift locally along `P₂ ⟶ P₃` and `P₁` is locally
Čech exact with parameter `0` (Čech degree `1`), then the morphism of direct images on `B` is
locally surjective. -/
theorem isLocallySurjective_of_isLocallyCechExact {P₁ P₂ P₃ : (Opens X)ᵒᵖ ⥤ AddCommGrpCat.{u}}
    (α : P₁ ⟶ P₂) (β : P₂ ⟶ P₃) (hαβ : α ≫ β = 0)
    (hα : ∀ W, Function.Injective (α.app W).hom)
    (hex : ∀ W (y : P₂.obj W), (β.app W).hom y = 0 → ∃ x, (α.app W).hom x = y)
    (h₂ : TopCat.Presheaf.IsSheaf P₂) (h₃ : TopCat.Presheaf.IsSheaf P₃) (hU : ⨆ i, U i = ⊤)
    {B : TopCat.{u}} (f : X ⟶ B) (hlift : CechLiftsLocally β f U 0)
    (h₁ : IsLocallyCechExact P₁ f U 0) :
    Presheaf.IsLocallySurjective (Opens.grothendieckTopology B)
      (Functor.whiskerLeft (Opens.map f).op β) := by
  constructor
  intro V s b hb
  obtain ⟨V₁, hV₁, hb₁, e₁, he₁⟩ := hlift b V hb (cechAug P₃ U _ s)
  have hβ : cechMap β U _ (0 + 1) (cechDiff P₂ U _ 0 e₁) = 0 := by
    rw [cechMap_cechDiff, he₁, ← cechRes_cechDiff, cechDiff_cechAug, map_zero]
  choose a ha using fun σ => hex _ _ (congrFun hβ σ)
  have haα : cechMap α U _ (0 + 1) a = cechDiff P₂ U _ 0 e₁ := funext ha
  have hca : cechDiff P₁ U _ (0 + 1) a = 0 := by
    have h0 : cechMap α U _ (0 + 1 + 1) (cechDiff P₁ U _ (0 + 1) a) = 0 := by
      rw [cechMap_cechDiff, haα, cechDiff_cechDiff]
    funext σ
    apply hα
    rw [Pi.zero_apply, map_zero]
    exact congrFun h0 σ
  obtain ⟨V₂, hV₂, hb₂, a', ha'⟩ := h₁ b V₁ hb₁ a hca
  have hcg : cechDiff P₂ U _ 0 (cechRes P₂ U (preimage_mono f hV₂) 0 e₁ -
      cechMap α U _ 0 a') = 0 := by
    rw [map_sub, ← cechRes_cechDiff, ← cechMap_cechDiff, ha', ← haα, cechMap_cechRes, sub_self]
  obtain ⟨t, ht⟩ := exists_cechAug_eq h₂ hU _ _ hcg
  refine ⟨V₂, homOfLE (hV₂.trans hV₁), ⟨t, ?_⟩, hb₂⟩
  change (β.app (op ((Opens.map f).obj V₂))).hom t =
    presheafRes P₃ (preimage_mono f (hV₂.trans hV₁)) s
  apply eq_of_cechAug_eq h₃ hU
  rw [← cechMap_cechAug, ht, map_sub, cechMap_comp α β, hαβ, cechMap_zero, sub_zero,
    cechMap_cechRes, he₁, cechRes_cechRes, cechRes_cechAug]

end Sheaf

end Langlands.Cohomology.ArtinComparison
