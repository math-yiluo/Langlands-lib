import Langlands.LinearAlgebra.FiniteSimpleTrace
import Langlands.Stabilization.Ordinary.Spectral.DiscreteCoefficients

/-! # Finite families of simple modules on projected discrete tests -/

noncomputable section

open scoped Classical
open Langlands.Global Langlands.TraceFormula.Ordinary

namespace Langlands.Stabilization.Ordinary.Spectral.DiscreteInduction

open AdelicDiscrete

universe w u v z b d k
variable {F : Type} [Field F] [NumberField F]

/-- A subspace of level tests acting through an algebra on a finite list
of inequivalent simple modules. The algebra can be an image algebra. -/
structure TraceBlock (X : Site.{w} F) (α : Type z) where
  level : X.data.Level
  tests : Submodule ℂ level.Tests
  active : Finset α
  R : Type b
  [ring : Ring R]
  [algebra : Algebra ℂ R]
  action : tests →ₗ[ℂ] R
  onto : Function.Surjective action
  V : active → Type d
  [add : ∀ a, AddCommGroup (V a)]
  [complex : ∀ a, Module ℂ (V a)]
  [rep : ∀ a, Module R (V a)]
  [tower : ∀ a, IsScalarTower ℂ R (V a)]
  [finite : ∀ a, FiniteDimensional ℂ (V a)]
  [simple : ∀ a, IsSimpleModule R (V a)]
  distinct : Pairwise fun a b => ¬ Nonempty (V a ≃ₗ[R] V b)

variable {X : Site.{w} F} {α : Type z}

namespace TraceBlock

attribute [local instance] ring algebra add complex rep tower finite simple

variable (B : TraceBlock X α)

def push : B.tests →ₗ[ℂ] X.Test := (extend B.level).comp B.tests.subtype

/-- Unnormalized trace of the action, extended by zero outside this block. -/
def form (a : α) : B.tests →ₗ[ℂ] ℂ :=
  if h : a ∈ B.active then
    let V := B.V ⟨a, h⟩
    (LinearMap.trace ℂ V).comp ((Algebra.lsmul ℂ ℂ V).toLinearMap.comp B.action)
  else 0

theorem form_mem (f : B.tests) (a : B.active) :
    B.form a.val f = LinearMap.trace ℂ (B.V a)
      (DistribSMul.toLinearMap ℂ (B.V a) (B.action f)) := by
  rw [form, dite_eq_left a.property]
  rfl

theorem form_outside (f : B.tests) {a : α} (ha : a ∉ B.active) : B.form a f = 0 := by
  rw [form, dite_eq_right ha, LinearMap.zero_apply]

theorem isolate (a : B.active) :
    ∃ f : B.tests, B.form a.val f ≠ 0 ∧ ∀ b ≠ a.val, B.form b f = 0 := by
  obtain ⟨r, hr⟩ := FiniteSimpleTrace.exists_action_projection B.V B.distinct a
  obtain ⟨f, hf⟩ := B.onto r
  refine ⟨f, ?_, fun b hb => ?_⟩
  · have : Nontrivial (B.V a) := IsSimpleModule.nontrivial B.R (B.V a)
    rw [B.form_mem, hf, hr a, ite_eq_left rfl, LinearMap.trace_id]
    exact Nat.cast_ne_zero.mpr (Module.finrank_pos (R := ℂ) (M := B.V a)).ne'
  · by_cases h : b ∈ B.active
    · let j : B.active := ⟨b, h⟩
      have hne : j ≠ a := fun h' => hb (congrArg Subtype.val h')
      rw [B.form_mem f j, hf, hr j, ite_eq_right hne, map_zero]
    · exact B.form_outside f h

def represents (x : X.Test) : Prop := ∃ f, B.push f = x

def agrees (D : TraceBlock X α) : Prop :=
  ∀ f g, B.push f = D.push g → ∀ a, B.form a f = D.form a g

end TraceBlock

/-- The traces agree on overlaps of the extended tests. Every pair of
projected tuples has representatives in one block. -/
structure TraceCover (X : Site.{w} F) (α : Type z) where
  I : Type k
  block : I → TraceBlock.{w,z,b,d} X α
  covers : ∀ x y : X.Test, ∃ i, (block i).represents x ∧ (block i).represents y
  visible : ∀ a, ∃ i, a ∈ (block i).active
  agree : ∀ i j, (block i).agrees (block j)

namespace TraceCover

variable (C : TraceCover X α)

private theorem exists_value (x : X.Test) :
    ∃ y : α →₀ ℂ, ∀ i f, (C.block i).push f = x → ∀ a, y a = (C.block i).form a f := by
  obtain ⟨i, ⟨f, rfl⟩, _⟩ := C.covers x x
  have hf : (Function.support fun a => (C.block i).form a f).Finite := by
    refine (C.block i).active.finite_toSet.subset ?_
    intro a ha
    exact Classical.byContradiction fun hn => ha ((C.block i).form_outside f hn)
  exact ⟨Finsupp.ofSupportFinite _ hf, fun j g h => C.agree i j f g h.symm⟩

def value (x : X.Test) : α →₀ ℂ := (C.exists_value x).choose

theorem value_push (i : C.I) (f : (C.block i).tests) (a : α) :
    C.value ((C.block i).push f) a = (C.block i).form a f :=
  (C.exists_value _).choose_spec i f rfl a

private def assemble {Y : Type*} [AddCommGroup Y] [Module ℂ Y]
    {ι : Type*} (Z : ι → Type*) [az : ∀ i, AddCommMonoid (Z i)] [mz : ∀ i, Module ℂ (Z i)]
    (p : ∀ i, Z i →ₗ[ℂ] Y) (q : ∀ i, α → Z i →ₗ[ℂ] ℂ)
    (v : Y → α →₀ ℂ) (hv : ∀ i f a, v (p i f) a = q i a f)
    (hc : ∀ x y, ∃ i, (∃ f, p i f = x) ∧ (∃ g, p i g = y)) :
    Y →ₗ[ℂ] (α →₀ ℂ) where
  toFun := v
  map_add' x y := by
    obtain ⟨i, ⟨f, rfl⟩, g, rfl⟩ := hc x y
    refine Finsupp.ext fun a => ?_
    rw [← map_add, Finsupp.add_apply, hv, hv, hv, map_add]
  map_smul' c x := by
    obtain ⟨i, ⟨f, rfl⟩, _⟩ := hc x x
    refine Finsupp.ext fun a => ?_
    rw [← map_smul, Finsupp.smul_apply, hv, hv, map_smul, RingHom.id_apply]

def eval : X.Test →ₗ[ℂ] (α →₀ ℂ) :=
  assemble (fun i => (C.block i).tests)
    (az := fun i => Submodule.addCommMonoid (C.block i).tests)
    (mz := fun i => Submodule.module (C.block i).tests) (fun i => (C.block i).push)
    (fun i => (C.block i).form) C.value C.value_push C.covers

theorem eval_push (i : C.I) (f : (C.block i).tests) (a : α) :
    C.eval ((C.block i).push f) a = (C.block i).form a f :=
  C.value_push i f a

theorem independent : IndependentOn (fun a x => C.eval x a) Set.univ := by
  intro c _ hz
  funext a
  obtain ⟨i, hi⟩ := C.visible a
  obtain ⟨f, hn, hf⟩ := (C.block i).isolate ⟨a, hi⟩
  have h := hz ((C.block i).push f) (Set.mem_univ _)
  simp only [C.eval_push] at h
  rw [tsum_eq_single a (fun b hb => by rw [hf b hb, mul_zero])] at h
  exact (mul_eq_zero.mp h).resolve_right hn

def coordinates : CharacterCoordinates X.Test α := ⟨C.eval, C.independent⟩

end TraceCover

namespace Diagram.Parameters

variable {ι : Type u} {A : Diagram.{w,u} F ι} (P : Parameters.{w,u,v} A)
  (i : ι) (t : ℝ) (ν : P.Ω i)

/-- Compare with ordinary support only on the individual level tests. -/
def extensionOfTraceCover (C : TraceCover (A.site i) α) (loc : P.AtLabel i t ν ↪ α)
    (h : ∀ π j f, (C.block j).form (loc π) f =
      (C.block j).level.value ((A.site i).data.tag π.val) f.val) : P.Extension i t ν where
  Index := α
  chars := C.coordinates
  loc := loc
  agrees π x := by
    obtain ⟨j, ⟨f, rfl⟩, _⟩ := C.covers x x
    exact (C.eval_push j f (loc π)).trans (h π j f)

end Diagram.Parameters

end Langlands.Stabilization.Ordinary.Spectral.DiscreteInduction
