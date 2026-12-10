import Mathlib.Topology.Sets.Opens
import Mathlib.Analysis.Complex.Basic
import Mathlib.Algebra.Algebra.Subalgebra.Basic
import Mathlib.LinearAlgebra.Pi
import Mathlib.Algebra.BigOperators.Pi

/-! # Sheaves of modules over a sheaf of complex functions

This file sets up a concrete theory of sheaves of modules over a sheaf of complex-valued
functions on a topological space, sufficient for Cartan's theory of coherent sheaves on cubes.

* `HolStructure X`: for every open set `U` a subalgebra `sec U` of the complex functions on `U`,
  stable under restriction and local in the sense that a function which locally belongs to the
  subalgebra belongs to it.
* `CSheaf 𝒪`: a sheaf of modules over `𝒪`, given by its modules of sections over all open sets,
  restriction maps compatible with the scalar action, and the sheaf axioms (a locally vanishing
  section vanishes; compatible families of sections over a cover glue).
* `free 𝒪 m`: the free sheaf `𝒪^m`.
* `rel F ν`: the sheaf of relations of finitely many sections `ν₁, …, νₘ` of `F` over `U`. Its
  sections over `V` are the tuples `h ∈ 𝒪(V)^m` with `∑ hᵢ νᵢ = 0` over every open subset of
  `V ∩ U`.
* `Generates F ν`: the sections `ν` over `U` generate every stalk of `F` at points of `U`.
* `LocFinGen F Y`, `Coherent F Y`: local finite generation over `Y`, and coherence over `Y` (local
  finite generation of `F` and of all relation sheaves of finitely many sections over open
  subsets of `Y`). -/

noncomputable section
set_option autoImplicit false

namespace Langlands.Analysis.SeveralComplex.CartanCube

open TopologicalSpace

variable {X : Type} [TopologicalSpace X]

/-- Restriction of a function on an open set `U` to an open subset `V ≤ U`. -/
def restrictFun {U V : Opens X} (h : V ≤ U) (f : U → ℂ) : V → ℂ := fun x => f ⟨x.1, h x.2⟩

/-- A sheaf of complex function algebras on `X`: for every open `U` a subalgebra of the
functions `U → ℂ`, stable under restriction and determined locally. -/
structure HolStructure (X : Type) [TopologicalSpace X] where
  /-- The functions declared holomorphic on `U`. -/
  sec : ∀ U : Opens X, Subalgebra ℂ (U → ℂ)
  /-- Restrictions of holomorphic functions are holomorphic. -/
  res_mem : ∀ {U V : Opens X} (h : V ≤ U) {f : U → ℂ}, f ∈ sec U → restrictFun h f ∈ sec V
  /-- A function which is holomorphic near every point is holomorphic. -/
  mem_of_local : ∀ {U : Opens X} (f : U → ℂ),
    (∀ x : U, ∃ V : Opens X, ∃ h : V ≤ U, x.1 ∈ V ∧ restrictFun h f ∈ sec V) → f ∈ sec U

namespace HolStructure

variable (𝒪 : HolStructure X)

/-- Restriction of holomorphic functions as a morphism of algebras. -/
def resAlg {U V : Opens X} (h : V ≤ U) : 𝒪.sec U →ₐ[ℂ] 𝒪.sec V where
  toFun f := ⟨restrictFun h f, 𝒪.res_mem h f.2⟩
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl

@[simp] lemma resAlg_apply {U V : Opens X} (h : V ≤ U) (f : 𝒪.sec U) (x : V) :
    ((𝒪.resAlg h f : 𝒪.sec V) : V → ℂ) x = (f : U → ℂ) ⟨x.1, h x.2⟩ := rfl

@[simp] lemma resAlg_refl {U : Opens X} (f : 𝒪.sec U) : 𝒪.resAlg (le_refl U) f = f := rfl

@[simp] lemma resAlg_resAlg {U V W : Opens X} (h₁ : V ≤ U) (h₂ : W ≤ V) (f : 𝒪.sec U) :
    𝒪.resAlg h₂ (𝒪.resAlg h₁ f) = 𝒪.resAlg (h₂.trans h₁) f := rfl

lemma resAlg_self {U : Opens X} (h : U ≤ U) (f : 𝒪.sec U) : 𝒪.resAlg h f = f := rfl

/-- Two holomorphic functions on `U` agreeing near every point agree. -/
lemma ext_of_local {U : Opens X} (f g : 𝒪.sec U)
    (hfg : ∀ x ∈ U, ∃ V : Opens X, ∃ h : V ≤ U, x ∈ V ∧ 𝒪.resAlg h f = 𝒪.resAlg h g) :
    f = g := by
  apply Subtype.ext
  funext x
  obtain ⟨V, h, hxV, he⟩ := hfg x.1 x.2
  have := congrArg (fun k : 𝒪.sec V => (k : V → ℂ) ⟨x.1, hxV⟩) he
  simpa using this

/-- Holomorphic functions on the members of a cover which agree on overlaps glue to a
holomorphic function. -/
lemma exists_glue {U : Opens X} {ι : Type} (𝒰 : ι → Opens X) (h𝒰 : ∀ i, 𝒰 i ≤ U)
    (hcov : ∀ x ∈ U, ∃ i, x ∈ 𝒰 i) (f : ∀ i, 𝒪.sec (𝒰 i))
    (hf : ∀ i j, 𝒪.resAlg (inf_le_left : 𝒰 i ⊓ 𝒰 j ≤ 𝒰 i) (f i) =
      𝒪.resAlg (inf_le_right : 𝒰 i ⊓ 𝒰 j ≤ 𝒰 j) (f j)) :
    ∃ g : 𝒪.sec U, ∀ i, 𝒪.resAlg (h𝒰 i) g = f i := by
  classical
  choose c hc using hcov
  have hval : ∀ i (y : X) (hyi : y ∈ 𝒰 i) (hyU : y ∈ U),
      (f (c y hyU)).1 ⟨y, hc y hyU⟩ = (f i).1 ⟨y, hyi⟩ := by
    intro i y hyi hyU
    have := congrArg (fun k : 𝒪.sec (𝒰 (c y hyU) ⊓ 𝒰 i) =>
      k.1 ⟨y, Opens.mem_inf.2 ⟨hc y hyU, hyi⟩⟩) (hf (c y hyU) i)
    simpa using this
  let g : U → ℂ := fun y => (f (c y.1 y.2)).1 ⟨y.1, hc y.1 y.2⟩
  have hres : ∀ i, restrictFun (h𝒰 i) g = (f i).1 := by
    intro i
    funext y
    exact hval i y.1 y.2 (h𝒰 i y.2)
  have hg : g ∈ 𝒪.sec U := by
    refine 𝒪.mem_of_local g fun y => ⟨𝒰 (c y.1 y.2), h𝒰 _, hc y.1 y.2, ?_⟩
    rw [hres]
    exact (f _).2
  exact ⟨⟨g, hg⟩, fun i => Subtype.ext (hres i)⟩

end HolStructure

/-- A sheaf of modules over the sheaf of function algebras `𝒪`. -/
structure CSheaf (𝒪 : HolStructure X) where
  /-- The module of sections over an open set. -/
  M : Opens X → Type
  [acg : ∀ U, AddCommGroup (M U)]
  [mod : ∀ U, Module (𝒪.sec U) (M U)]
  /-- Restriction of sections. -/
  res : ∀ {U V : Opens X}, V ≤ U → M U →+ M V
  res_smul : ∀ {U V : Opens X} (h : V ≤ U) (a : 𝒪.sec U) (s : M U),
    res h (a • s) = 𝒪.resAlg h a • res h s
  res_self : ∀ {U : Opens X} (h : U ≤ U) (s : M U), res h s = s
  res_res : ∀ {U V W : Opens X} (h₁ : V ≤ U) (h₂ : W ≤ V) (s : M U),
    res h₂ (res h₁ s) = res (h₂.trans h₁) s
  /-- A section vanishing near every point vanishes. -/
  eq_zero_of_local : ∀ {U : Opens X} (s : M U),
    (∀ x ∈ U, ∃ V : Opens X, ∃ h : V ≤ U, x ∈ V ∧ res h s = 0) → s = 0
  /-- Compatible sections over the members of a cover glue. -/
  glue : ∀ {U : Opens X} {ι : Type} (𝒰 : ι → Opens X) (h𝒰 : ∀ i, 𝒰 i ≤ U),
    (∀ x ∈ U, ∃ i, x ∈ 𝒰 i) → ∀ s : ∀ i, M (𝒰 i),
    (∀ i j, res (inf_le_left : 𝒰 i ⊓ 𝒰 j ≤ 𝒰 i) (s i) =
      res (inf_le_right : 𝒰 i ⊓ 𝒰 j ≤ 𝒰 j) (s j)) →
    ∃ t : M U, ∀ i, res (h𝒰 i) t = s i

attribute [instance] CSheaf.acg CSheaf.mod

namespace CSheaf

variable {𝒪 : HolStructure X} (F : CSheaf 𝒪)

lemma res_sum {U V : Opens X} (h : V ≤ U) {ι : Type} (S : Finset ι) (s : ι → F.M U) :
    F.res h (∑ i ∈ S, s i) = ∑ i ∈ S, F.res h (s i) :=
  map_sum (F.res h) s S

lemma res_sum_smul {U V : Opens X} (h : V ≤ U) {m : ℕ} (a : Fin m → 𝒪.sec U)
    (s : Fin m → F.M U) :
    F.res h (∑ i, a i • s i) = ∑ i, 𝒪.resAlg h (a i) • F.res h (s i) := by
  rw [res_sum]
  simp only [F.res_smul]

/-- Two sections agreeing near every point agree. -/
lemma ext_of_local {U : Opens X} (s t : F.M U)
    (hst : ∀ x ∈ U, ∃ V : Opens X, ∃ h : V ≤ U, x ∈ V ∧ F.res h s = F.res h t) : s = t := by
  rw [← sub_eq_zero]
  refine F.eq_zero_of_local _ fun x hx => ?_
  obtain ⟨V, h, hxV, he⟩ := hst x hx
  exact ⟨V, h, hxV, by rw [map_sub, he, sub_self]⟩

/-- Gluing of two sections over two open sets. -/
lemma exists_glue₂ {U' U'' : Opens X} (s' : F.M U') (s'' : F.M U'')
    (h : F.res (inf_le_left : U' ⊓ U'' ≤ U') s' = F.res (inf_le_right : U' ⊓ U'' ≤ U'') s'') :
    ∃ t : F.M (U' ⊔ U''), F.res le_sup_left t = s' ∧ F.res le_sup_right t = s'' := by
  let 𝒰 : Bool → Opens X := fun b => cond b U' U''
  let s : ∀ b, F.M (𝒰 b) := fun b => Bool.rec (motive := fun b => F.M (𝒰 b)) s'' s' b
  have hcomp : ∀ i j, F.res (inf_le_left : 𝒰 i ⊓ 𝒰 j ≤ 𝒰 i) (s i) =
      F.res (inf_le_right : 𝒰 i ⊓ 𝒰 j ≤ 𝒰 j) (s j) := by
    intro i j
    cases i <;> cases j
    · rfl
    · show F.res (inf_le_left : U'' ⊓ U' ≤ U'') s'' = F.res (inf_le_right : U'' ⊓ U' ≤ U') s'
      have h1 := congrArg (F.res (inf_comm U'' U').le) h
      rw [F.res_res, F.res_res] at h1
      exact h1.symm
    · exact h
    · rfl
  have h𝒰 : ∀ b, 𝒰 b ≤ U' ⊔ U'' := fun b => by
    cases b
    · exact le_sup_right
    · exact le_sup_left
  obtain ⟨t, ht⟩ := F.glue 𝒰 h𝒰 (fun x hx => by
    rcases Opens.mem_sup.1 hx with hx | hx
    · exact ⟨true, hx⟩
    · exact ⟨false, hx⟩) s hcomp
  exact ⟨t, ht true, ht false⟩

end CSheaf

/-! ### Free sheaves -/

/-- The free sheaf `𝒪^m`. -/
abbrev free (𝒪 : HolStructure X) (m : ℕ) : CSheaf 𝒪 where
  M U := Fin m → 𝒪.sec U
  res h :=
    { toFun := fun s i => 𝒪.resAlg h (s i)
      map_zero' := by funext i; simp
      map_add' := fun s t => by funext i; simp }
  res_smul h a s := by funext i; simp
  res_self h s := rfl
  res_res h₁ h₂ s := rfl
  eq_zero_of_local s hs := by
    funext i
    refine 𝒪.ext_of_local _ _ fun x hx => ?_
    obtain ⟨V, h, hxV, he⟩ := hs x hx
    exact ⟨V, h, hxV, by simpa using congrFun he i⟩
  glue 𝒰 h𝒰 hcov s hs := by
    have := fun i => 𝒪.exists_glue 𝒰 h𝒰 hcov (fun k => s k i) (fun k l => congrFun (hs k l) i)
    choose g hg using this
    exact ⟨g, fun k => funext fun i => hg i k⟩

namespace free

variable {𝒪 : HolStructure X}

@[simp] lemma res_apply {m : ℕ} {U V : Opens X} (h : V ≤ U) (s : (free 𝒪 m).M U) (i : Fin m) :
    (free 𝒪 m).res h s i = 𝒪.resAlg h (s i) := rfl

/-- The standard basis of `𝒪^m` over `U`. -/
def basis (𝒪 : HolStructure X) (m : ℕ) (U : Opens X) (i : Fin m) : (free 𝒪 m).M U :=
  Pi.single i 1

end free

/-! ### Generation and relations -/

variable {𝒪 : HolStructure X}

/-- The sections `ν₁, …, νₘ` of `F` over `U` generate every stalk of `F` at points of `U`: every
section over an open `V ≤ U` is, near every point of `V`, a linear combination of the
restrictions of the `νᵢ`. -/
def Generates (F : CSheaf 𝒪) {U : Opens X} {ι : Type} [Fintype ι] (ν : ι → F.M U) : Prop :=
  ∀ (V : Opens X) (hV : V ≤ U) (s : F.M V) (x : X), x ∈ V →
    ∃ (W : Opens X) (hW : W ≤ V), x ∈ W ∧
      ∃ a : ι → 𝒪.sec W, F.res hW s = ∑ i, a i • F.res (hW.trans hV) (ν i)

/-- `F` is locally finitely generated over `Y`. -/
def LocFinGen (F : CSheaf 𝒪) (Y : Opens X) : Prop :=
  ∀ x ∈ Y, ∃ (U : Opens X) (_ : U ≤ Y), x ∈ U ∧ ∃ m, ∃ ν : Fin m → F.M U, Generates F ν

/-- The module of relations over `V` of sections `ν₁, …, νₘ` of `F` over `U`. -/
def relSub (F : CSheaf 𝒪) {U : Opens X} {m : ℕ} (ν : Fin m → F.M U) (V : Opens X) :
    Submodule (𝒪.sec V) (Fin m → 𝒪.sec V) where
  carrier := {a | ∀ (W : Opens X) (hWV : W ≤ V) (hWU : W ≤ U),
    ∑ i, 𝒪.resAlg hWV (a i) • F.res hWU (ν i) = 0}
  add_mem' := by
    intro a b ha hb W hWV hWU
    simp only [Pi.add_apply, map_add, add_smul, Finset.sum_add_distrib, ha W hWV hWU,
      hb W hWV hWU, add_zero]
  zero_mem' := by
    intro W hWV hWU
    simp
  smul_mem' := by
    intro c a ha W hWV hWU
    simp only [Pi.smul_apply, smul_eq_mul, map_mul, mul_smul]
    rw [← Finset.smul_sum, ha W hWV hWU, smul_zero]

lemma mem_relSub_iff (F : CSheaf 𝒪) {U V : Opens X} {m : ℕ} (ν : Fin m → F.M U) (hVU : V ≤ U)
    (a : Fin m → 𝒪.sec V) : a ∈ relSub F ν V ↔ ∑ i, a i • F.res hVU (ν i) = 0 := by
  constructor
  · intro ha
    simpa using ha V le_rfl hVU
  · intro ha W hWV hWU
    have := congrArg (F.res hWV) ha
    rw [F.res_sum_smul, map_zero] at this
    simpa only [F.res_res] using this

/-- The subsheaf of `G` given by submodules of sections which are stable under restriction and
determined locally. -/
def CSheaf.sub (G : CSheaf 𝒪) (P : ∀ V : Opens X, Submodule (𝒪.sec V) (G.M V))
    (hres : ∀ {V V' : Opens X} (h : V' ≤ V) (s : G.M V), s ∈ P V → G.res h s ∈ P V')
    (hloc : ∀ {V : Opens X} (s : G.M V),
      (∀ x ∈ V, ∃ W : Opens X, ∃ h : W ≤ V, x ∈ W ∧ G.res h s ∈ P W) → s ∈ P V) :
    CSheaf 𝒪 where
  M V := P V
  acg V := (P V).addCommGroup
  mod V := (P V).module
  res h :=
    { toFun := fun s => ⟨G.res h s.1, hres h s.1 s.2⟩
      map_zero' := Subtype.ext (map_zero (G.res h))
      map_add' := fun s t => Subtype.ext (map_add (G.res h) s.1 t.1) }
  res_smul h c s := Subtype.ext (G.res_smul h c s.1)
  res_self h s := Subtype.ext (G.res_self h s.1)
  res_res h₁ h₂ s := Subtype.ext (G.res_res h₁ h₂ s.1)
  eq_zero_of_local s hs := by
    refine Subtype.ext (G.eq_zero_of_local s.1 fun x hx => ?_)
    obtain ⟨W, h, hxW, he⟩ := hs x hx
    exact ⟨W, h, hxW, congrArg Subtype.val he⟩
  glue {V ι} 𝒰 h𝒰 hcov s hs := by
    obtain ⟨t, ht⟩ := G.glue 𝒰 h𝒰 hcov (fun i => (s i).1)
      (fun i j => congrArg Subtype.val (hs i j))
    refine ⟨⟨t, hloc t fun x hx => ?_⟩, fun i => Subtype.ext (ht i)⟩
    obtain ⟨i, hi⟩ := hcov x hx
    exact ⟨𝒰 i, h𝒰 i, hi, by rw [ht i]; exact (s i).2⟩

@[simp] lemma CSheaf.sub_res_val (G : CSheaf 𝒪) (P : ∀ V : Opens X, Submodule (𝒪.sec V) (G.M V))
    (hres) (hloc) {V V' : Opens X} (h : V' ≤ V) (s : (G.sub P hres hloc).M V) :
    ((G.sub P hres hloc).res h s).1 = G.res h s.1 := rfl

/-- The inclusion of sections of a subsheaf into the sections of the ambient sheaf. -/
def CSheaf.subVal (G : CSheaf 𝒪) (P : ∀ V : Opens X, Submodule (𝒪.sec V) (G.M V)) (hres) (hloc)
    (V : Opens X) : (G.sub P hres hloc).M V →ₗ[𝒪.sec V] G.M V :=
  (P V).subtype

@[simp] lemma CSheaf.subVal_apply (G : CSheaf 𝒪) (P : ∀ V : Opens X, Submodule (𝒪.sec V) (G.M V))
    (hres) (hloc) (V : Opens X) (s : (G.sub P hres hloc).M V) :
    G.subVal P hres hloc V s = s.1 := rfl

lemma CSheaf.subVal_injective (G : CSheaf 𝒪) (P : ∀ V : Opens X, Submodule (𝒪.sec V) (G.M V))
    (hres) (hloc) (V : Opens X) : Function.Injective (G.subVal P hres hloc V) :=
  (P V).injective_subtype

lemma CSheaf.subVal_res (G : CSheaf 𝒪) (P : ∀ V : Opens X, Submodule (𝒪.sec V) (G.M V))
    (hres) (hloc) {V V' : Opens X} (h : V' ≤ V) (s : (G.sub P hres hloc).M V) :
    G.subVal P hres hloc V' ((G.sub P hres hloc).res h s) = G.res h (G.subVal P hres hloc V s) :=
  rfl

lemma CSheaf.subVal_mem (G : CSheaf 𝒪) (P : ∀ V : Opens X, Submodule (𝒪.sec V) (G.M V))
    (hres) (hloc) (V : Opens X) (s : (G.sub P hres hloc).M V) : G.subVal P hres hloc V s ∈ P V :=
  s.2

/-- A section of `G` lying in the subsheaf, as a section of the subsheaf. -/
def CSheaf.subMk (G : CSheaf 𝒪) (P : ∀ V : Opens X, Submodule (𝒪.sec V) (G.M V)) (hres) (hloc)
    {V : Opens X} (s : G.M V) (hs : s ∈ P V) : (G.sub P hres hloc).M V := ⟨s, hs⟩

@[simp] lemma CSheaf.subVal_subMk (G : CSheaf 𝒪) (P : ∀ V : Opens X, Submodule (𝒪.sec V) (G.M V))
    (hres) (hloc) {V : Opens X} (s : G.M V) (hs : s ∈ P V) :
    G.subVal P hres hloc V (G.subMk P hres hloc s hs) = s := rfl

lemma CSheaf.sub_congr (G : CSheaf 𝒪) {P P' : ∀ V : Opens X, Submodule (𝒪.sec V) (G.M V)}
    (hP : P = P') (hres hloc hres' hloc') : G.sub P hres hloc = G.sub P' hres' hloc' := by
  subst hP
  rfl

lemma relSub_res (F : CSheaf 𝒪) {U : Opens X} {m : ℕ} (ν : Fin m → F.M U) {V V' : Opens X}
    (h : V' ≤ V) (a : Fin m → 𝒪.sec V) (ha : a ∈ relSub F ν V) :
    (free 𝒪 m).res h a ∈ relSub F ν V' :=
  fun W hWV' hWU => ha W (hWV'.trans h) hWU

lemma relSub_local (F : CSheaf 𝒪) {U : Opens X} {m : ℕ} (ν : Fin m → F.M U) {V : Opens X}
    (a : Fin m → 𝒪.sec V)
    (ha : ∀ x ∈ V, ∃ W : Opens X, ∃ h : W ≤ V, x ∈ W ∧ (free 𝒪 m).res h a ∈ relSub F ν W) :
    a ∈ relSub F ν V := by
  intro W hWV hWU
  refine F.eq_zero_of_local _ fun x hx => ?_
  obtain ⟨W₀, h₀, hx₀, ha₀⟩ := ha x (hWV hx)
  refine ⟨W ⊓ W₀, inf_le_left, Opens.mem_inf.2 ⟨hx, hx₀⟩, ?_⟩
  rw [F.res_sum_smul]
  simp only [F.res_res, 𝒪.resAlg_resAlg]
  exact ha₀ (W ⊓ W₀) inf_le_right (inf_le_left.trans hWU)

/-- The sheaf of relations of sections `ν₁, …, νₘ` of `F` over `U`, a subsheaf of `𝒪^m`. Over
open subsets of `U` its sections are the relations `∑ aᵢ νᵢ = 0`. -/
def rel (F : CSheaf 𝒪) {U : Opens X} {m : ℕ} (ν : Fin m → F.M U) : CSheaf 𝒪 :=
  (free 𝒪 m).sub (relSub F ν) (fun h a ha => relSub_res F ν h a ha)
    (fun a ha => relSub_local F ν a ha)


/-- The inclusion of relations into tuples of holomorphic functions. -/
def relVal (F : CSheaf 𝒪) {U : Opens X} {m : ℕ} (ν : Fin m → F.M U) (V : Opens X) :
    (rel F ν).M V →ₗ[𝒪.sec V] (Fin m → 𝒪.sec V) :=
  (relSub F ν V).subtype

lemma relVal_apply (F : CSheaf 𝒪) {U : Opens X} {m : ℕ} (ν : Fin m → F.M U)
    (V : Opens X) (s : (rel F ν).M V) : relVal F ν V s = s.1 := rfl

lemma relVal_injective (F : CSheaf 𝒪) {U : Opens X} {m : ℕ} (ν : Fin m → F.M U)
    (V : Opens X) : Function.Injective (relVal F ν V) :=
  (relSub F ν V).injective_subtype

lemma relVal_mem (F : CSheaf 𝒪) {U : Opens X} {m : ℕ} (ν : Fin m → F.M U) (V : Opens X)
    (s : (rel F ν).M V) : relVal F ν V s ∈ relSub F ν V := s.2

/-- A relation over `V`, as a section of the relation sheaf. -/
def relMk (F : CSheaf 𝒪) {U : Opens X} {m : ℕ} (ν : Fin m → F.M U) {V : Opens X}
    (a : Fin m → 𝒪.sec V) (ha : a ∈ relSub F ν V) : (rel F ν).M V := ⟨a, ha⟩

@[simp] lemma relVal_relMk (F : CSheaf 𝒪) {U : Opens X} {m : ℕ} (ν : Fin m → F.M U)
    {V : Opens X} (a : Fin m → 𝒪.sec V) (ha : a ∈ relSub F ν V) :
    relVal F ν V (relMk F ν a ha) = a := rfl

@[simp] lemma relVal_res_apply (F : CSheaf 𝒪) {U : Opens X} {m : ℕ} (ν : Fin m → F.M U)
    {V V' : Opens X} (h : V' ≤ V) (s : (rel F ν).M V) (i : Fin m) :
    relVal F ν V' ((rel F ν).res h s) i = 𝒪.resAlg h (relVal F ν V s i) := rfl

/-- The relation modules of sections of a subsheaf are those of the same sections of the
ambient sheaf. -/
lemma relSub_sub (G : CSheaf 𝒪) (P : ∀ V : Opens X, Submodule (𝒪.sec V) (G.M V)) (hres) (hloc)
    {U : Opens X} {k : ℕ} (ρ : Fin k → (G.sub P hres hloc).M U) (V : Opens X) :
    relSub (G.sub P hres hloc) ρ V = relSub G (fun j => (ρ j).1) V := by
  ext a
  refine forall_congr' fun W => forall_congr' fun hWV => forall_congr' fun hWU => ?_
  rw [← (G.subVal_injective P hres hloc W).eq_iff, map_zero, map_sum]
  simp only [map_smul, CSheaf.subVal_res]
  exact Iff.rfl

lemma rel_sub (G : CSheaf 𝒪) (P : ∀ V : Opens X, Submodule (𝒪.sec V) (G.M V)) (hres) (hloc)
    {U : Opens X} {k : ℕ} (ρ : Fin k → (G.sub P hres hloc).M U) :
    rel (G.sub P hres hloc) ρ = rel G (fun j => (ρ j).1) :=
  CSheaf.sub_congr _ (funext fun V => relSub_sub G P hres hloc ρ V) _ _ _ _

/-! ### Morphisms and kernels -/

/-- A morphism of sheaves of `𝒪`-modules. -/
structure CSheaf.Hom (G F : CSheaf 𝒪) where
  /-- The linear map on sections over `V`. -/
  app : ∀ V : Opens X, G.M V →ₗ[𝒪.sec V] F.M V
  naturality : ∀ {V V' : Opens X} (h : V' ≤ V) (s : G.M V), F.res h (app V s) = app V' (G.res h s)

lemma CSheaf.ker_res {G F : CSheaf 𝒪} (p : G.Hom F) {V V' : Opens X} (h : V' ≤ V) (s : G.M V)
    (hs : s ∈ LinearMap.ker (p.app V)) : G.res h s ∈ LinearMap.ker (p.app V') := by
  simp only [LinearMap.mem_ker] at hs ⊢
  rw [← p.naturality, hs, map_zero]

lemma CSheaf.ker_loc {G F : CSheaf 𝒪} (p : G.Hom F) {V : Opens X} (s : G.M V)
    (hs : ∀ x ∈ V, ∃ W : Opens X, ∃ h : W ≤ V, x ∈ W ∧ G.res h s ∈ LinearMap.ker (p.app W)) :
    s ∈ LinearMap.ker (p.app V) := by
  simp only [LinearMap.mem_ker]
  refine F.eq_zero_of_local _ fun x hx => ?_
  obtain ⟨W, h, hxW, hW⟩ := hs x hx
  exact ⟨W, h, hxW, by rw [p.naturality]; exact hW⟩

/-- The kernel of a morphism, a subsheaf of its source. -/
def CSheaf.ker {G F : CSheaf 𝒪} (p : G.Hom F) : CSheaf 𝒪 :=
  G.sub (fun V => LinearMap.ker (p.app V)) (fun h s hs => CSheaf.ker_res p h s hs)
    (fun s hs => CSheaf.ker_loc p s hs)

/-- `F` is coherent over `Y`: locally finitely generated, and every relation sheaf of finitely
many sections over an open subset `U` of `Y` is locally finitely generated over `U`. -/
def Coherent (F : CSheaf 𝒪) (Y : Opens X) : Prop :=
  LocFinGen F Y ∧ ∀ (U : Opens X), U ≤ Y → ∀ (m : ℕ) (ν : Fin m → F.M U), LocFinGen (rel F ν) U

end Langlands.Analysis.SeveralComplex.CartanCube
