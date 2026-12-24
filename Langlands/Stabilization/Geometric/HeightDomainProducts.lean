import Langlands.Stabilization.Geometric.CompactOrbitalCut
import Langlands.Stabilization.Geometric.LeviDomainSupport
import Langlands.Stabilization.Geometric.TraceRepresentatives

/-! # Single-place products on the central height domain -/

noncomputable section
set_option autoImplicit false
open Langlands.Global
open scoped Classical Pointwise CategoryTheory.MonObj

universe u v w t

namespace Langlands.Stabilization.Geometric

open GeometricTests
attribute [local instance] domainTopology

variable {F : Type u} [Field F] [NumberField F] {G : GlobalKGroup F}
    {Z : GlobalCentralTorus G} {ζ : Z.Character} {V : Finset (Place F)}
    {T : GeometricTests ζ V} {Γ : V → Type v}

/-- Exact agreement on central translates of any prescribed compact subset
of the height domain and on a finite list of local arguments. -/
def HeightDomainCut {H : Type*} [AddCommGroup H] [Module ℂ H] {A : Type*}
    (Z : GlobalCentralTorus G) (V : Finset (Place F))
    (r : H →ₗ[ℂ] (Z.Domain V → ℂ)) (o : H →ₗ[ℂ] (A → ℂ)) (C : Submodule ℂ H) : Prop :=
  ∀ (f : H) (K : Set (Z.Domain V)), IsCompact K → ∀ U : Set A, U.Finite → ∃ g ∈ C,
    (∀ x y, y ∈ K → ∀ z : Z.Points V,
      forgetHeight Z V x = ⟨y.1, Z.embedAt V y.1 z * y.2.val⟩ → r g x = r f x) ∧
    Function.support (r g) ⊆ Function.support (r f) ∧ Set.EqOn (o g) (o f) U

/-- Pull a local cut back to the central height domain along a continuous
coordinate carrying central translates into central translates. -/
theorem CompactOrbitalCut.heightDomain {H M A : Type*} [AddCommGroup H] [Module ℂ H]
    [Group M] [TopologicalSpace M] {W : Subgroup M} {r : H →ₗ[ℂ] (M → ℂ)}
    {o : H →ₗ[ℂ] (A → ℂ)} {C : Submodule ℂ H} (h : CompactOrbitalCut W r o C)
    (ρ : Z.Domain V → M) (hc : Continuous ρ)
    (hz : ∀ x y : Z.Domain V, ∀ z : Z.Points V,
      forgetHeight Z V x = ⟨y.1, Z.embedAt V y.1 z * y.2.val⟩ → ∃ w : W, ρ x = w.val * ρ y) :
    HeightDomainCut Z V (LinearMap.pi fun x => (LinearMap.proj (ρ x)).comp r) o C := by
  intro f K hK U hU
  obtain ⟨g, hg, he, hs, ho⟩ := h f _ (hK.image hc) U hU
  refine ⟨g, hg, ?_, fun x hx => hs (show ρ x ∈ Function.support (r g) from hx), ho⟩
  intro x y hy z hx
  obtain ⟨w, hw⟩ := hz x y z hx
  exact he (show ρ x ∈ (W : Set M) * (ρ '' K) from
    ⟨w.val, w.property, ρ y, ⟨y, hy, rfl⟩, hw.symm⟩)

/-- Multiplication of the local evaluations pulled back to a common domain. -/
def domainProduct {I X : Type*} [Fintype I] {H : I → Type*}
    [∀ i, AddCommGroup (H i)] [∀ i, Module ℂ (H i)] (r : ∀ i, H i →ₗ[ℂ] (X → ℂ)) :
    MultilinearMap ℂ H (X → ℂ) :=
  MultilinearMap.pi fun x => (MultilinearMap.mkPiAlgebra ℂ I ℂ).compLinearMap
    fun i => (LinearMap.proj x).comp (r i)

@[simp] theorem domainProduct_apply {I X : Type*} [Fintype I] {H : I → Type*}
    [∀ i, AddCommGroup (H i)] [∀ i, Module ℂ (H i)] (r : ∀ i, H i →ₗ[ℂ] (X → ℂ))
    (f : ∀ i, H i) (x : X) : domainProduct r f x = ∏ i, r i (f i) x := rfl

/-- A family with one distinguished local space. Membership in the test
space is required only on products with compact distinguished factor. -/
structure HeightDomainProducts (T : GeometricTests ζ V) (Γ : V → Type v) (v : V) where
  H : V → Type w
  [add : ∀ i, AddCommGroup (H i)]
  [mod : ∀ i, Module ℂ (H i)]
  cusp : ∀ i, Submodule ℂ (H i)
  r : ∀ i, H i →ₗ[ℂ] (Z.Domain V → ℂ)
  o : ∀ i, H i →ₗ[ℂ] (Γ i → ℂ)
  C : Submodule ℂ (H v)
  cut : HeightDomainCut Z V (r v) (o v) C
  support : ∀ f, CompactSupportMod Z V (domainProduct r f)
  compactMem : ∀ f, f v ∈ C → domainProduct r f ∈ T.space

namespace HeightDomainProducts

attribute [instance] HeightDomainProducts.add HeightDomainProducts.mod

variable {v : V} (D : HeightDomainProducts T Γ v)

theorem replace (f : ∀ i, D.H i) (U : Set (Γ v)) (hU : U.Finite) :
    ∃ g ∈ D.C, domainProduct D.r (Function.update f v g) = domainProduct D.r f ∧
      Set.EqOn (D.o v g) (D.o v (f v)) U := by
  obtain ⟨K, hK, h⟩ := D.support f
  obtain ⟨g, hg, he, hs, ho⟩ := D.cut (f v) K hK U hU
  refine ⟨g, hg, ?_, ho⟩
  funext x
  by_cases hx : domainProduct D.r f x = 0
  · have hz : ∃ i ∈ Finset.univ, D.r i (f i) x = 0 := Finset.prod_eq_zero_iff.mp hx
    obtain ⟨i, hi, hzero⟩ := hz
    rw [hx, domainProduct_apply]
    apply Finset.prod_eq_zero hi
    by_cases hiv : i = v
    · subst i
      rw [Function.update_self]
      exact by_contra fun hn => hs hn hzero
    · rwa [Function.update_of_ne hiv]
  · obtain ⟨y, hy, z, hz⟩ := h x (subset_closure hx)
    rw [domainProduct_apply, domainProduct_apply]
    apply Finset.prod_congr rfl
    intro i _
    by_cases hiv : i = v
    · subst i
      rw [Function.update_self]
      exact he x y hy z hz
    · rw [Function.update_of_ne hiv]

theorem mem (f : ∀ i, D.H i) : domainProduct D.r f ∈ T.space := by
  obtain ⟨g, hg, he, -⟩ := D.replace f ∅ Set.finite_empty
  rw [← he]
  exact D.compactMem _ (by rwa [Function.update_self])

/-- The multilinear family on the actual trace test space. -/
def tests : TraceProducts ↥V T.space where
  H := D.H
  prod := (domainProduct D.r).codRestrict T.space D.mem
  cusp := D.cusp

variable {A : Type t} (loc : A → ∀ i, Γ i) (ℓ : A → T.space →ₗ[ℂ] ℂ)

/-- Factorization of the geometric distributions on compact products. -/
def CompactFactors : Prop :=
  ∀ (f : ∀ i, D.H i) (hf : f v ∈ D.C) (a : A),
    ℓ a ⟨domainProduct D.r f, D.compactMem f hf⟩ = ∏ i, D.o i (f i) (loc a i)

theorem product (h : D.CompactFactors loc ℓ) (f : ∀ i, D.H i) (a : A) :
    ℓ a (D.tests.prod f) = ∏ i, D.o i (f i) (loc a i) := by
  obtain ⟨g, hg, he, ho⟩ := D.replace f {loc a v} (Set.finite_singleton _)
  have hg' : Function.update f v g v ∈ D.C := by rwa [Function.update_self]
  have he' : D.tests.prod f = ⟨_, D.compactMem _ hg'⟩ := Subtype.ext he.symm
  rw [he', h _ hg' a]
  apply Finset.prod_congr rfl
  intro i _
  by_cases hiv : i = v
  · subst i
    rw [Function.update_self]
    exact ho (Set.mem_singleton _)
  · rw [Function.update_of_ne hiv]

end HeightDomainProducts

end Langlands.Stabilization.Geometric
