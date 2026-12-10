import Mathlib.RingTheory.SimpleModule.Isotypic
import Mathlib.Algebra.DirectSum.Module
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Semisimple modules with equal multiplicities

Two semisimple modules over a `k`-algebra are isomorphic when every simple submodule of
either has `Hom`-spaces of the same finite `k`-dimension into both, and all isotypic
components are finitely generated.
-/

noncomputable section

set_option autoImplicit false

namespace Langlands.SemisimpleHomMultiplicity

open Module

variable {k A : Type*} [Field k] [Ring A] [Algebra k A]

section Hom

variable {M : Type*} [AddCommGroup M] [Module A M] [Module k M] [IsScalarTower k A M]
  (S : Type*) [AddCommGroup S] [Module A S] [Module k S] [IsScalarTower k A S]

/-- The range of a map from a simple module lies in the isotypic component of its type. -/
theorem range_le_isotypicComponent [IsSimpleModule A S] (f : S →ₗ[A] M) :
    LinearMap.range f ≤ isotypicComponent A M S := by
  rcases f.injective_or_eq_zero with hf | rfl
  · exact le_sSup ⟨(LinearEquiv.ofInjective f hf).symm⟩
  · simp

/-- Maps from a simple module land in the isotypic component of its type. -/
def homIsotypicEquiv [IsSimpleModule A S] :
    (S →ₗ[A] isotypicComponent A M S) ≃ₗ[k] (S →ₗ[A] M) where
  toFun f := (isotypicComponent A M S).subtype ∘ₗ f
  map_add' f g := LinearMap.comp_add _ _ _
  map_smul' a f := by ext; simp
  invFun f := f.codRestrict (isotypicComponent A M S)
    (fun x => range_le_isotypicComponent S f ⟨x, rfl⟩)
  left_inv f := by ext; simp
  right_inv f := by ext; simp

/-- Postcomposition with an isomorphism. -/
def homCongrRight {P : Type*} [AddCommGroup P] [Module A P] [Module k P] [IsScalarTower k A P]
    (e : M ≃ₗ[A] P) : (S →ₗ[A] M) ≃ₗ[k] (S →ₗ[A] P) where
  toFun f := e.toLinearMap ∘ₗ f
  map_add' f g := LinearMap.comp_add _ _ _
  map_smul' a f := by ext x; exact e.toLinearMap.map_smul_of_tower a (f x)
  invFun f := e.symm.toLinearMap ∘ₗ f
  left_inv f := by ext; simp
  right_inv f := by ext; simp

/-- Precomposition with an isomorphism. -/
def homCongrLeft {P : Type*} [AddCommGroup P] [Module A P] [Module k P] [IsScalarTower k A P]
    (e : S ≃ₗ[A] P) : (S →ₗ[A] M) ≃ₗ[k] (P →ₗ[A] M) where
  toFun f := f ∘ₗ e.symm.toLinearMap
  map_add' f g := LinearMap.add_comp _ _ _
  map_smul' a f := by ext; simp
  invFun f := f ∘ₗ e.toLinearMap
  left_inv f := by ext; simp
  right_inv f := by ext; simp

/-- Maps into a finite power are tuples of maps. -/
def homPiEquiv (n : ℕ) : (S →ₗ[A] (Fin n → M)) ≃ₗ[k] (Fin n → (S →ₗ[A] M)) where
  toFun F i := LinearMap.proj i ∘ₗ F
  map_add' F G := by ext; simp
  map_smul' a F := by ext; simp
  invFun G := LinearMap.pi G
  left_inv F := by ext; simp
  right_inv G := by ext; simp

/-- The dimension of the maps from `S` into a module isomorphic to `S ^ n`. -/
theorem finrank_hom_of_linearEquiv_fun [FiniteDimensional k (S →ₗ[A] S)] {n : ℕ}
    (e : M ≃ₗ[A] (Fin n → S)) :
    finrank k (S →ₗ[A] M) = n * finrank k (S →ₗ[A] S) := by
  rw [((homCongrRight (k := k) S e).trans (homPiEquiv (k := k) S n)).finrank_eq,
    Module.finrank_pi_fintype]
  simp

omit [Module k S] [IsScalarTower k A S] in
/-- A nonzero map from a simple module produces an isomorphic simple submodule. -/
theorem exists_simple_linearEquiv_of_finrank_pos [IsSimpleModule A S]
    (h : 0 < finrank k (S →ₗ[A] M)) :
    ∃ m : Submodule A M, IsSimpleModule A m ∧ Nonempty (m ≃ₗ[A] S) := by
  have : Nontrivial (S →ₗ[A] M) := Module.nontrivial_of_finrank_pos h
  obtain ⟨f, hf0⟩ := exists_ne (0 : S →ₗ[A] M)
  have hf : Function.Injective f := f.injective_or_eq_zero.resolve_right hf0
  have e := LinearEquiv.ofInjective f hf
  exact ⟨LinearMap.range f, IsSimpleModule.congr e.symm, ⟨e.symm⟩⟩

/-- The identity of a simple module gives positive dimension. -/
theorem finrank_end_pos [IsSimpleModule A S] [FiniteDimensional k (S →ₗ[A] S)] :
    0 < finrank k (S →ₗ[A] S) := by
  have : Nontrivial S := IsSimpleModule.nontrivial A S
  have : Nontrivial (S →ₗ[A] S) := by
    refine ⟨⟨LinearMap.id, 0, fun h => ?_⟩⟩
    obtain ⟨x, hx⟩ := exists_ne (0 : S)
    exact hx (by simpa using LinearMap.congr_fun h x)
  exact Module.finrank_pos

/-- Isotypic components of the same simple type with equal `Hom`-dimensions are isomorphic. -/
theorem nonempty_isotypicComponent_linearEquiv {N : Type*} [AddCommGroup N] [Module A N]
    [Module k N] [IsScalarTower k A N] [IsSimpleModule A S] [FiniteDimensional k (S →ₗ[A] S)]
    [Module.Finite A (isotypicComponent A M S)] [Module.Finite A (isotypicComponent A N S)]
    (h : finrank k (S →ₗ[A] M) = finrank k (S →ₗ[A] N)) :
    Nonempty (isotypicComponent A M S ≃ₗ[A] isotypicComponent A N S) := by
  obtain ⟨n, ⟨e⟩⟩ := (IsIsotypicOfType.isotypicComponent A M S).linearEquiv_fun
  obtain ⟨n', ⟨e'⟩⟩ := (IsIsotypicOfType.isotypicComponent A N S).linearEquiv_fun
  have hM := finrank_hom_of_linearEquiv_fun (k := k) S e
  have hN := finrank_hom_of_linearEquiv_fun (k := k) S e'
  rw [(homIsotypicEquiv (k := k) S).finrank_eq] at hM hN
  have hn : n = n' :=
    Nat.eq_of_mul_eq_mul_right (finrank_end_pos (k := k) S) (hM.symm.trans (h.trans hN))
  subst hn
  exact ⟨e.trans e'.symm⟩

omit [Module k S] [IsScalarTower k A S] in
/-- `Hom (S, -)` is additive on a short exact sequence whose middle term is semisimple. -/
theorem finrank_hom_eq_add {X Y Z : Type*} [AddCommGroup X] [Module A X] [Module k X]
    [IsScalarTower k A X] [AddCommGroup Y] [Module A Y] [Module k Y] [IsScalarTower k A Y]
    [AddCommGroup Z] [Module A Z] [Module k Z] [IsScalarTower k A Z] [IsSemisimpleModule A Y]
    (f : X →ₗ[A] Y) (g : Y →ₗ[A] Z) (hf : Function.Injective f) (hg : Function.Surjective g)
    (hfg : LinearMap.range f = LinearMap.ker g) [FiniteDimensional k (S →ₗ[A] X)]
    [FiniteDimensional k (S →ₗ[A] Y)] [FiniteDimensional k (S →ₗ[A] Z)] :
    finrank k (S →ₗ[A] Y) = finrank k (S →ₗ[A] X) + finrank k (S →ₗ[A] Z) := by
  let Φ : (S →ₗ[A] Y) →ₗ[k] (S →ₗ[A] Z) :=
    { toFun := fun F => g ∘ₗ F
      map_add' := fun F G => LinearMap.comp_add _ _ _
      map_smul' := fun a F => by ext x; exact g.map_smul_of_tower a (F x) }
  let Ψ : (S →ₗ[A] X) →ₗ[k] (S →ₗ[A] Y) :=
    { toFun := fun F => f ∘ₗ F
      map_add' := fun F G => LinearMap.comp_add _ _ _
      map_smul' := fun a F => by ext x; exact f.map_smul_of_tower a (F x) }
  have hΨ : Function.Injective Ψ := fun F G h =>
    LinearMap.ext fun x => hf (LinearMap.congr_fun h x)
  have hΦ : LinearMap.range Φ = ⊤ := by
    refine LinearMap.range_eq_top.mpr fun F => ?_
    obtain ⟨H, hH⟩ := IsSemisimpleModule.lifting_property g hg F
    exact ⟨H, hH⟩
  have hker : LinearMap.range Ψ = LinearMap.ker Φ := by
    ext F
    constructor
    · rintro ⟨F', rfl⟩
      refine LinearMap.mem_ker.mpr (LinearMap.ext fun x => ?_)
      have : f (F' x) ∈ LinearMap.ker g := hfg ▸ LinearMap.mem_range_self f (F' x)
      exact this
    · intro hF
      have hmem : ∀ x, F x ∈ LinearMap.range f := fun x => by
        rw [hfg]
        exact LinearMap.congr_fun (LinearMap.mem_ker.mp hF) x
      refine ⟨(LinearEquiv.ofInjective f hf).symm.toLinearMap ∘ₗ
        F.codRestrict (LinearMap.range f) hmem, LinearMap.ext fun x => ?_⟩
      change f ((LinearEquiv.ofInjective f hf).symm ⟨F x, hmem x⟩) = F x
      have h := LinearEquiv.ofInjective_apply f (h := hf)
        ((LinearEquiv.ofInjective f hf).symm ⟨F x, hmem x⟩)
      rw [LinearEquiv.apply_symm_apply] at h
      exact h.symm
  have h1 := LinearMap.finrank_range_add_finrank_ker Φ
  rw [hΦ, finrank_top, ← hker, LinearMap.finrank_range_of_inj hΨ] at h1
  omega

end Hom

/-- A simple submodule of the isotypic component of type `T` is isomorphic to `T`. -/
theorem nonempty_linearEquiv_of_le_isotypicComponent {P : Type*} [AddCommGroup P] [Module A P]
    (T : Type*) [AddCommGroup T] [Module A T] [IsSimpleModule A T] (m : Submodule A P)
    [IsSimpleModule A m] (hm : m ≤ isotypicComponent A P T) : Nonempty (m ≃ₗ[A] T) :=
  isIsotypicOfType_submodule_iff.mp (IsIsotypicOfType.isotypicComponent A P T) m hm

section Iso

variable {M N : Type*} [AddCommGroup M] [Module A M] [Module k M] [IsScalarTower k A M]
  [AddCommGroup N] [Module A N] [Module k N] [IsScalarTower k A N]

/-- The finite `Hom`-dimension from a simple submodule into its ambient module is positive. -/
theorem finrank_hom_pos (m : Submodule A M) [IsSimpleModule A m]
    [FiniteDimensional k (m →ₗ[A] M)] : 0 < finrank k (m →ₗ[A] M) := by
  have : Nontrivial m := IsSimpleModule.nontrivial A m
  have : Nontrivial (m →ₗ[A] M) := by
    refine ⟨⟨m.subtype, 0, fun h => ?_⟩⟩
    obtain ⟨x, hx⟩ := exists_ne (0 : m)
    exact hx (Subtype.ext (by simpa using LinearMap.congr_fun h x))
  exact Module.finrank_pos

/-- The endomorphisms of a simple submodule embed in its maps into the ambient module. -/
theorem finiteDimensional_end (m : Submodule A M) [FiniteDimensional k (m →ₗ[A] M)] :
    FiniteDimensional k (m →ₗ[A] m) := by
  let F : (m →ₗ[A] m) →ₗ[k] (m →ₗ[A] M) :=
    { toFun := fun f => m.subtype ∘ₗ f
      map_add' := fun f g => LinearMap.comp_add _ _ _
      map_smul' := fun a f => by ext; simp }
  exact FiniteDimensional.of_injective F fun f g hfg =>
    LinearMap.ext fun x => Subtype.ext (LinearMap.congr_fun hfg x)

/-- Two semisimple modules are isomorphic when every simple submodule of either has
`Hom`-spaces of the same finite dimension into both, and every isotypic component is finitely
generated. -/
theorem nonempty_linearEquiv [IsSemisimpleModule A M] [IsSemisimpleModule A N]
    (hM : ∀ c ∈ isotypicComponents A M, Module.Finite A c)
    (hN : ∀ c ∈ isotypicComponents A N, Module.Finite A c)
    (hMN : ∀ m : Submodule A M, IsSimpleModule A m →
      FiniteDimensional k (m →ₗ[A] M) ∧ finrank k (m →ₗ[A] M) = finrank k (m →ₗ[A] N))
    (hNM : ∀ m : Submodule A N, IsSimpleModule A m →
      FiniteDimensional k (m →ₗ[A] N) ∧ finrank k (m →ₗ[A] N) = finrank k (m →ₗ[A] M)) :
    Nonempty (M ≃ₗ[A] N) := by
  classical
  -- a simple type for each isotypic component of `M`
  have hS : ∀ c : isotypicComponents A M, ∃ S : Submodule A M,
      IsSimpleModule A S ∧ (c : Submodule A M) = isotypicComponent A M S := fun c => c.2
  choose S hSsimple hSc using hS
  have hpos : ∀ c, 0 < finrank k (S c →ₗ[A] N) := fun c => by
    have := hSsimple c
    obtain ⟨hfin, heq⟩ := hMN (S c) (hSsimple c)
    exact heq ▸ finrank_hom_pos (k := k) (S c)
  -- the component of `N` of the same type
  let Φ : isotypicComponents A M → Submodule A N := fun c => isotypicComponent A N (S c)
  have hΦmem : ∀ c, Φ c ∈ isotypicComponents A N := fun c => by
    have := hSsimple c
    obtain ⟨m', hm', ⟨e⟩⟩ := exists_simple_linearEquiv_of_finrank_pos (k := k) (S c) (hpos c)
    exact ⟨m', hm', e.isotypicComponent_eq.symm⟩
  have hΦinj : Function.Injective fun c => (⟨Φ c, hΦmem c⟩ : isotypicComponents A N) := by
    intro c₁ c₂ h
    have h' : Φ c₁ = Φ c₂ := congrArg Subtype.val h
    have := hSsimple c₁
    have := hSsimple c₂
    obtain ⟨m', hm', ⟨e⟩⟩ := exists_simple_linearEquiv_of_finrank_pos (k := k) (S c₁) (hpos c₁)
    have hle : m' ≤ isotypicComponent A N (S c₂) := by
      rw [← show Φ c₂ = isotypicComponent A N (S c₂) from rfl, ← h']
      exact (m'.le_isotypicComponent).trans_eq e.isotypicComponent_eq
    obtain ⟨e₂⟩ := nonempty_linearEquiv_of_le_isotypicComponent (S c₂) m' hle
    apply Subtype.ext
    rw [hSc c₁, hSc c₂]
    exact (e.symm.trans e₂).isotypicComponent_eq
  have hΦsurj : ∀ c' ∈ isotypicComponents A N, ∃ c, Φ c = c' := by
    rintro c' ⟨S', hS', rfl⟩
    obtain ⟨hfin, heq⟩ := hNM S' hS'
    have hpos' : 0 < finrank k (S' →ₗ[A] M) := heq ▸ finrank_hom_pos (k := k) S'
    obtain ⟨m, hm, ⟨e⟩⟩ := exists_simple_linearEquiv_of_finrank_pos (k := k) S' hpos'
    let c : isotypicComponents A M := ⟨isotypicComponent A M m, m, hm, rfl⟩
    have := hSsimple c
    have hle : m ≤ isotypicComponent A M (S c) := by
      rw [← hSc c]
      exact m.le_isotypicComponent
    obtain ⟨e₂⟩ := nonempty_linearEquiv_of_le_isotypicComponent (S c) m hle
    exact ⟨c, (e₂.symm.trans e).isotypicComponent_eq⟩
  -- component isomorphisms
  have hcomp : ∀ c : isotypicComponents A M,
      Nonempty ((c : Submodule A M) ≃ₗ[A] Φ c) := fun c => by
    have := hSsimple c
    obtain ⟨hfin, heq⟩ := hMN (S c) (hSsimple c)
    have : FiniteDimensional k (S c →ₗ[A] S c) := finiteDimensional_end (k := k) (S c)
    have : Module.Finite A (isotypicComponent A M (S c)) := hSc c ▸ hM c c.2
    have : Module.Finite A (isotypicComponent A N (S c)) := hN (Φ c) (hΦmem c)
    obtain ⟨e⟩ := nonempty_isotypicComponent_linearEquiv (k := k) (M := M) (N := N) (S c) heq
    exact ⟨(LinearEquiv.ofEq _ _ (hSc c)).trans e⟩
  have hIntM : DirectSum.IsInternal fun c : isotypicComponents A M => (c : Submodule A M) := by
    refine (DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top _).mpr
      ⟨(sSupIndep_iff _).mp (sSupIndep_isotypicComponents A M), ?_⟩
    rw [← sSup_eq_iSup']
    exact sSup_isotypicComponents A M
  have hIntN : DirectSum.IsInternal Φ := by
    refine (DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top _).mpr ⟨?_, ?_⟩
    · exact ((sSupIndep_iff _).mp (sSupIndep_isotypicComponents A N)).comp hΦinj
    · refine eq_top_iff.mpr ((sSup_isotypicComponents A N).symm.le.trans (sSup_le ?_))
      intro c' hc'
      obtain ⟨c, rfl⟩ := hΦsurj c' hc'
      exact le_iSup Φ c
  let eC : (DirectSum (isotypicComponents A M) fun c => (c : Submodule A M)) ≃ₗ[A]
      DirectSum (isotypicComponents A M) fun c => Φ c :=
    DFinsupp.mapRange.linearEquiv fun c => (hcomp c).some
  exact ⟨((LinearEquiv.ofBijective (DirectSum.coeLinearMap _) hIntM).symm.trans eC).trans
    (LinearEquiv.ofBijective (DirectSum.coeLinearMap Φ) hIntN)⟩

end Iso

end Langlands.SemisimpleHomMultiplicity
