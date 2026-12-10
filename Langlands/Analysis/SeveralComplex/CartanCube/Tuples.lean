import Langlands.Analysis.SeveralComplex.CartanCube.Coherence
import Mathlib.Data.Matrix.Block

/-! # Finite families of sections and matrices of functions

For a sheaf of modules `F` over a sheaf of function algebras `𝒪`, a family `ν : ι → F(U)` of
sections and a matrix `D : Matrix ι κ 𝒪(U)`, the family `ν D : κ → F(U)` has members
`(ν D)ₖ = ∑ᵢ Dᵢₖ νᵢ` (row vector times matrix). This file proves the algebra of this operation
(associativity, unit, restriction, block matrices) and the facts about generators used for
gluing: a family of which a generating family is a combination generates, generation is
invariant under reindexing and is a local property, and families of sections over two open sets
which agree on the overlap glue. -/

noncomputable section
set_option autoImplicit false

namespace Langlands.Analysis.SeveralComplex.CartanCube

open TopologicalSpace

variable {X : Type} [TopologicalSpace X] {𝒪 : HolStructure X}

/-- Finitely many open sets containing a set `K` contain a common open set containing `K`. -/
lemma exists_opens_le_of_finite {K : Set X} {κ : Type} [Finite κ] (W : κ → Opens X)
    (hW : ∀ k, K ⊆ W k) : ∃ W₀ : Opens X, K ⊆ W₀ ∧ ∀ k, W₀ ≤ W k :=
  ⟨⟨⋂ k, (W k : Set X), isOpen_iInter_of_finite fun k => (W k).isOpen⟩,
    Set.subset_iInter hW, fun k => Set.iInter_subset (fun k => (W k : Set X)) k⟩

namespace CSheaf

variable (F : CSheaf 𝒪)

/-- Restriction of a family of sections. -/
def resT {U V : Opens X} (h : V ≤ U) {ι : Type} (ν : ι → F.M U) : ι → F.M V :=
  fun i => F.res h (ν i)

@[simp] lemma resT_apply {U V : Opens X} (h : V ≤ U) {ι : Type} (ν : ι → F.M U) (i : ι) :
    F.resT h ν i = F.res h (ν i) := rfl

@[simp] lemma resT_resT {U V W : Opens X} (h₁ : V ≤ U) (h₂ : W ≤ V) {ι : Type}
    (ν : ι → F.M U) : F.resT h₂ (F.resT h₁ ν) = F.resT (h₂.trans h₁) ν :=
  funext fun i => F.res_res h₁ h₂ (ν i)

@[simp] lemma resT_self {U : Opens X} (h : U ≤ U) {ι : Type} (ν : ι → F.M U) :
    F.resT h ν = ν :=
  funext fun i => F.res_self h (ν i)

/-- The family `ν D` with members `∑ᵢ Dᵢₖ νᵢ`. -/
def tupMul {U : Opens X} {ι κ : Type} [Fintype ι] (ν : ι → F.M U) (D : Matrix ι κ (𝒪.sec U)) :
    κ → F.M U :=
  fun k => ∑ i, D i k • ν i

lemma tupMul_apply {U : Opens X} {ι κ : Type} [Fintype ι] (ν : ι → F.M U)
    (D : Matrix ι κ (𝒪.sec U)) (k : κ) : F.tupMul ν D k = ∑ i, D i k • ν i := rfl

lemma tupMul_mul {U : Opens X} {ι κ ζ : Type} [Fintype ι] [Fintype κ] (ν : ι → F.M U)
    (D : Matrix ι κ (𝒪.sec U)) (D' : Matrix κ ζ (𝒪.sec U)) :
    F.tupMul (F.tupMul ν D) D' = F.tupMul ν (D * D') := by
  funext l
  simp only [tupMul, Matrix.mul_apply, Finset.smul_sum, Finset.sum_smul, smul_smul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => by rw [mul_comm]

lemma tupMul_one {U : Opens X} {ι : Type} [Fintype ι] [DecidableEq ι] (ν : ι → F.M U) :
    F.tupMul ν 1 = ν := by
  funext k
  simp [tupMul, Matrix.one_apply, ite_smul]

lemma resT_tupMul {U V : Opens X} (h : V ≤ U) {ι κ : Type} [Fintype ι] (ν : ι → F.M U)
    (D : Matrix ι κ (𝒪.sec U)) :
    F.resT h (F.tupMul ν D) = F.tupMul (F.resT h ν) (D.map (𝒪.resAlg h)) := by
  funext k
  simp [tupMul, resT, F.res_smul]

lemma tupMul_add {U : Opens X} {ι κ : Type} [Fintype ι] (ν : ι → F.M U)
    (D D' : Matrix ι κ (𝒪.sec U)) : F.tupMul ν (D + D') = F.tupMul ν D + F.tupMul ν D' := by
  funext k
  simp [tupMul, add_smul, Finset.sum_add_distrib]

lemma tupMul_sub {U : Opens X} {ι κ : Type} [Fintype ι] (ν : ι → F.M U)
    (D D' : Matrix ι κ (𝒪.sec U)) : F.tupMul ν (D - D') = F.tupMul ν D - F.tupMul ν D' := by
  funext k
  simp [tupMul, sub_smul, Finset.sum_sub_distrib]

lemma tupMul_add_left {U : Opens X} {ι κ : Type} [Fintype ι] (ν ν' : ι → F.M U)
    (D : Matrix ι κ (𝒪.sec U)) : F.tupMul (ν + ν') D = F.tupMul ν D + F.tupMul ν' D := by
  funext k
  simp [tupMul, smul_add, Finset.sum_add_distrib]

lemma tupMul_zero_left {U : Opens X} {ι κ : Type} [Fintype ι] (D : Matrix ι κ (𝒪.sec U)) :
    F.tupMul (0 : ι → F.M U) D = 0 := by
  funext k
  simp [tupMul]

lemma tupMul_sumElim_fromBlocks {U : Opens X} {ι ι' κ κ' : Type} [Fintype ι] [Fintype ι']
    (a : ι → F.M U) (b : ι' → F.M U) (P : Matrix ι κ (𝒪.sec U)) (Q : Matrix ι κ' (𝒪.sec U))
    (R : Matrix ι' κ (𝒪.sec U)) (S : Matrix ι' κ' (𝒪.sec U)) :
    F.tupMul (Sum.elim a b) (Matrix.fromBlocks P Q R S) =
      Sum.elim (F.tupMul a P + F.tupMul b R) (F.tupMul a Q + F.tupMul b S) := by
  funext k
  cases k <;> simp [tupMul, Fintype.sum_sum_type]

/-- Families of sections over two open sets agreeing on the overlap glue. -/
lemma exists_glueT₂ {U' U'' : Opens X} {ι : Type} (s' : ι → F.M U') (s'' : ι → F.M U'')
    (h : F.resT (inf_le_left : U' ⊓ U'' ≤ U') s' = F.resT (inf_le_right : U' ⊓ U'' ≤ U'') s'') :
    ∃ t : ι → F.M (U' ⊔ U''), F.resT le_sup_left t = s' ∧ F.resT le_sup_right t = s'' := by
  have := fun i => F.exists_glue₂ (s' i) (s'' i) (congrFun h i)
  choose t ht using this
  exact ⟨t, funext fun i => (ht i).1, funext fun i => (ht i).2⟩

end CSheaf

/-! ### Generators -/

variable {F : CSheaf 𝒪}

/-- If a generating family is a combination of a family `τ`, then `τ` generates. -/
lemma Generates.of_comb {U : Opens X} {ι κ : Type} [Fintype ι] [Fintype κ] {ν : ι → F.M U}
    {τ : κ → F.M U} (hν : Generates F ν) (D : Matrix κ ι (𝒪.sec U)) (h : ν = F.tupMul τ D) :
    Generates F τ := by
  subst h
  intro V hV s x hx
  obtain ⟨W, hW, hxW, a, ha⟩ := hν V hV s x hx
  refine ⟨W, hW, hxW, fun k => ∑ i, a i * 𝒪.resAlg (hW.trans hV) (D k i), ?_⟩
  rw [ha]
  simp only [CSheaf.tupMul, map_sum, F.res_smul, Finset.smul_sum, smul_smul, Finset.sum_smul]
  exact Finset.sum_comm

/-- Generation is invariant under reindexing. -/
lemma Generates.comp_equiv {U : Opens X} {ι κ : Type} [Fintype ι] [Fintype κ] {ν : ι → F.M U}
    (hν : Generates F ν) (e : κ ≃ ι) : Generates F (ν ∘ e) := by
  intro V hV s x hx
  obtain ⟨W, hW, hxW, a, ha⟩ := hν V hV s x hx
  refine ⟨W, hW, hxW, a ∘ e, ?_⟩
  rw [ha]
  exact (Equiv.sum_comp e (fun i => a i • F.res (hW.trans hV) (ν i))).symm

/-- Generation is a local property. -/
lemma Generates.of_local {U : Opens X} {ι : Type} [Fintype ι] {ν : ι → F.M U}
    (h : ∀ x ∈ U, ∃ (U' : Opens X) (hU' : U' ≤ U), x ∈ U' ∧ Generates F (F.resT hU' ν)) :
    Generates F ν := by
  intro V hV s x hx
  obtain ⟨U', hU', hxU', hgen⟩ := h x (hV hx)
  obtain ⟨W, hW, hxW, a, ha⟩ :=
    hgen (V ⊓ U') inf_le_right (F.res inf_le_left s) x (Opens.mem_inf.2 ⟨hx, hxU'⟩)
  refine ⟨W, hW.trans inf_le_left, hxW, a, ?_⟩
  rw [F.res_res] at ha
  simpa [F.res_res] using ha

/-- A family over `U' ⊔ U''` whose restrictions to `U'` and to `U''` generate, generates. -/
lemma Generates.of_sup {U' U'' : Opens X} {ι : Type} [Fintype ι] {ν : ι → F.M (U' ⊔ U'')}
    (h' : Generates F (F.resT le_sup_left ν)) (h'' : Generates F (F.resT le_sup_right ν)) :
    Generates F ν :=
  Generates.of_local fun _x hx => (Opens.mem_sup.1 hx).elim
    (fun hx' => ⟨U', le_sup_left, hx', h'⟩) (fun hx'' => ⟨U'', le_sup_right, hx'', h''⟩)

end Langlands.Analysis.SeveralComplex.CartanCube
