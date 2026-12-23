import Langlands.Stabilization.Geometric.ParabolicSplitting
import Langlands.Stabilization.Ordinary.TestRestrictions

/-! # Linearity of finite coefficient expansions and parabolic sums -/

noncomputable section
set_option autoImplicit false
open Langlands.Global Langlands.Stabilization.Ordinary.TestRestrictions
open scoped Classical

universe u v w r

namespace Langlands.Stabilization.Geometric

section

variable {T A : Type*} [AddCommGroup T] [Module ℂ T] (L : A → T →ₗ[ℂ] ℂ)

/-- Sum of a family of linear forms with pointwise finite support. -/
def finiteForm (h : ∀ t, (Function.support fun i => L i t).Finite) : T →ₗ[ℂ] ℂ where
  toFun t := ∑ᶠ i, L i t
  map_add' t s := by
    simp only [map_add]
    exact finsum_add_distrib (h t) (h s)
  map_smul' z t := by
    simp only [map_smul, RingHom.id_apply, smul_finsum]

/-- The tests on which the expansion has finite support. -/
def finiteTests : Submodule ℂ T where
  carrier := {t | (Function.support fun i => L i t).Finite}
  zero_mem' := by simp
  add_mem' {x y} hx hy := by
    change (Function.support fun i => L i x).Finite at hx
    change (Function.support fun i => L i y).Finite at hy
    change (Function.support fun i => L i (x + y)).Finite
    simp only [map_add]
    exact (hx.union hy).subset (Function.support_add (fun i => L i x) (fun i => L i y))
  smul_mem' z x hx := by
    change (Function.support fun i => L i x).Finite at hx
    change (Function.support fun i => L i (z • x)).Finite
    simp only [map_smul]
    exact hx.subset (Function.support_const_smul_subset z (fun i => L i x))

variable {ι : Type*} {H : ι → Type*} [∀ i, AddCommGroup (H i)] [∀ i, Module ℂ (H i)]
  {p : MultilinearMap ℂ H T} {P : (∀ i, H i) → Prop}

/-- On a product span it suffices to establish finiteness on generators. -/
theorem finiteTests_of_products (h : ∀ f, P f → (Function.support fun i => L i (p f)).Finite) :
    products p P ≤ finiteTests L :=
  products_le.mpr h

def productForm (h : ∀ f, P f → (Function.support fun i => L i (p f)).Finite) :
    products p P →ₗ[ℂ] ℂ :=
  finiteForm (fun i => (L i).domRestrict (products p P))
    (fun t => finiteTests_of_products L h t.property)

theorem productForm_apply (h : ∀ f, P f → (Function.support fun i => L i (p f)).Finite)
    (t : products p P) : productForm L h t = ∑ᶠ i, L i t.val := rfl

end

namespace ParabolicTerms

variable {F : Type u} [Field F] [NumberField F] {G : GlobalKGroup F}
    {Z : GlobalCentralTorus G} {ζ : Z.Character} {V : Finset (Place F)}
    {TV : GeometricTests ζ V} (P : ParabolicTerms.{u,v,w,r} TV)
    (h : ∀ f, P.FiniteAt f)

def invariantParForm : TV.space →ₗ[ℂ] ℂ :=
  ∑ M : P.Levi, P.weylRatio M • finiteForm
    (fun γ => (P.term M).coefficients.a γ • (P.term M).weighted γ)
    (fun f => (h f M).1)

def endoscopicParForm : TV.space →ₗ[ℂ] ℂ :=
  ∑ M : P.Levi, P.weylRatio M • finiteForm
    (fun γ => (P.term M).coefficients.aEnd γ • (P.term M).endoscopicWeighted γ)
    (fun f => (h f M).2.1)

def stableParForm : TV.space →ₗ[ℂ] ℂ :=
  ∑ M : P.Levi, P.weylRatio M •
    ∑ e : (P.term M).Endo, (((P.term M).endo e).iota : ℂ) • finiteForm
      (fun δ => P.stableCoefficient M e δ • ((P.term M).endo e).stableWeighted δ)
      (fun f => (h f M).2.2 e)

@[simp] theorem invariantParForm_apply (f : TV.space) :
    P.invariantParForm h f = P.invariantPar f := by
  simp only [invariantParForm, LinearMap.sum_apply, LinearMap.smul_apply]
  rfl

@[simp] theorem endoscopicParForm_apply (f : TV.space) :
    P.endoscopicParForm h f = P.endoscopicPar f := by
  simp only [endoscopicParForm, LinearMap.sum_apply, LinearMap.smul_apply]
  rfl

@[simp] theorem stableParForm_apply (f : TV.space) :
    P.stableParForm h f = P.stablePar f := by
  simp only [stableParForm, LinearMap.sum_apply, LinearMap.smul_apply]
  rfl

end ParabolicTerms
end Langlands.Stabilization.Geometric
