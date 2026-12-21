import Langlands.Automorphic.GroupSchemeInvariantForms
import Langlands.TraceFormula.TwistedDiscrete.CanonicalSelectedTrace

/-! # Equivariant and locally symmetric global Hecke spaces -/

noncomputable section
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
open Langlands.Global Langlands.Global.AdelicGroupPoints
open Langlands.Automorphic.GroupSchemeFunctions
open Langlands.TraceFormula.TwistedDiscrete

namespace Langlands.Stabilization.Global

variable (F : Type) [Field F] [NumberField F]
  (G : GroupScheme (Spec (CommRingCat.of F))) [IsAffine G.X.left]

local notation "A" => AdelicGroupPoints F G
local notation "Ainf" => InfiniteAdelicGroupPoints F G
local notation "Afin" => FiniteAdelicGroupPoints F G

/-- Coordinates for functions on the component `x θ` of an adelic triplet.
The compact groups and central character are specified before choosing a type. -/
structure HeckeData where
  θ : A ≃ₜ* A
  X : Subgroup A
  closed : IsClosed (X : Set A)
  central : X ≤ Subgroup.center A
  fixed : ∀ z : X, θ z = z.val
  χ : X →ₜ* ℂˣ
  K : Subgroup Ainf
  compact : IsCompact (K : Set Ainf)
  Kf : OpenSubgroup Afin
  compact_finite : IsCompact (Kf : Set Afin)

variable {F G}
namespace HeckeData

variable (D : HeckeData F G)

/-- A finite dimensional bound on matrix coefficients at infinity and a finite level. -/
structure Bound where
  coeff : Submodule ℂ (D.K → ℂ)
  finite : FiniteDimensional ℂ coeff
  level : OpenSubgroup Afin
  le : level ≤ D.Kf

/-- Both translation actions on functions of `x θ` respect this bound. -/
def HasBound (b : D.Bound) (f : A → ℂ) : Prop :=
  (∀ x : A, (fun k : D.K => f ((ofInfinite F G k.val)⁻¹ * x)) ∈ b.coeff) ∧
  (∀ x : A, (fun k : D.K => f (x * D.θ (ofInfinite F G k.val))) ∈ b.coeff) ∧
  (∀ k ∈ b.level, ∀ x : A, f (ofFinite F G k * x) = f x) ∧
  (∀ k ∈ b.level, ∀ x : A, f (x * D.θ (ofFinite F G k)) = f x)

/-- Support is contained in a compact set times the central subgroup. -/
def CompactMod (f : A → ℂ) : Prop :=
  ∃ C : Set A, IsCompact C ∧ ∀ x : A, f x ≠ 0 → ∃ y ∈ C, ∃ z : D.X, y * z.val = x

/-- The equivariant global Hecke module in the left chart. -/
def space : Submodule ℂ (A → ℂ) where
  carrier := {f | IsAdelicSmoothFunction F G f ∧ D.CompactMod f ∧
    (∀ x : A, ∀ z : D.X, f (x * z.val) = f x * ((D.χ z)⁻¹ : ℂˣ).val) ∧
    ∃ b : D.Bound, D.HasBound b f}
  zero_mem' := by
    refine ⟨⟨continuous_const, fun _ => Submodule.zero_mem _, ⊤, isOpen_univ, ?_⟩,
      ⟨∅, isCompact_empty, ?_⟩, ?_, ⟨⊥, inferInstance, D.Kf, le_rfl⟩, ?_⟩
    · intros; rfl
    · intro x hx; exact (hx rfl).elim
    · simp
    · exact ⟨fun _ => Submodule.zero_mem _, fun _ => Submodule.zero_mem _,
        fun _ _ _ => rfl, fun _ _ _ => rfl⟩
  add_mem' := by
    rintro f g ⟨⟨hf, hfinf, U, hU, hfU⟩, ⟨C, hC, hfC⟩, ef, b, l, r, i, j⟩
      ⟨⟨hg, hginf, V, hV, hgV⟩, ⟨E, hE, hgE⟩, eg, c, l', r', i', j'⟩
    let := b.finite
    let := c.finite
    refine ⟨⟨hf.add hg, fun a => Submodule.add_mem _ (hfinf a) (hginf a),
        U ⊓ V, hU.inter hV, ?_⟩, ⟨C ∪ E, hC.union hE, ?_⟩, ?_,
      ⟨b.coeff ⊔ c.coeff, inferInstance, b.level ⊓ c.level, inf_le_left.trans b.le⟩,
      ?_, ?_, ?_, ?_⟩
    · intro k hk x; simp only [Pi.add_apply, hfU k hk.1, hgV k hk.2]
    · intro x hx
      by_cases h : f x = 0
      · obtain ⟨y, hy, hz⟩ := hgE x (by simpa [h] using hx)
        exact ⟨y, Or.inr hy, hz⟩
      · obtain ⟨y, hy, hz⟩ := hfC x h
        exact ⟨y, Or.inl hy, hz⟩
    · intro x z; simp only [Pi.add_apply, ef, eg, add_mul]
    · exact fun x => Submodule.mem_sup.mpr ⟨_, l x, _, l' x, rfl⟩
    · exact fun x => Submodule.mem_sup.mpr ⟨_, r x, _, r' x, rfl⟩
    · intro k hk x; simp only [Pi.add_apply, i k hk.1, i' k hk.2]
    · intro k hk x; simp only [Pi.add_apply, j k hk.1, j' k hk.2]
  smul_mem' := by
    rintro a f ⟨⟨hf, hfinf, U, hU, hfU⟩, ⟨C, hC, hfC⟩, ef, b, l, r, i, j⟩
    refine ⟨⟨continuous_const.smul hf, fun x => Submodule.smul_mem _ a (hfinf x),
        U, hU, ?_⟩, ⟨C, hC, ?_⟩, ?_, b, fun x => b.coeff.smul_mem a (l x),
      fun x => b.coeff.smul_mem a (r x), ?_, ?_⟩
    · intro k hk x; simp only [Pi.smul_apply, hfU k hk]
    · intro x hx; exact hfC x (fun h => hx (by simp [h]))
    · intro x z; simp only [Pi.smul_apply, ef, smul_eq_mul, mul_assoc]
    · intro k hk x; simp only [Pi.smul_apply, i k hk]
    · intro k hk x; simp only [Pi.smul_apply, j k hk]

/-- The space at `S`, with all infinite places implicit. -/
def atLevel (L : ∀ p : FinitePlace F, OpenSubgroup (PlaceGroupPoints F G (.inr p)))
    (S : Finset (FinitePlace F)) : Submodule ℂ (A → ℂ) where
  carrier := {f | f ∈ D.space ∧ ∀ k ∈ CanonicalSelectedTrace.outside (G := G) L S,
    ∀ x : A, f (k * x) = f x ∧ f (x * D.θ k) = f x}
  zero_mem' := ⟨D.space.zero_mem, fun _ _ _ => ⟨rfl, rfl⟩⟩
  add_mem' := by
    rintro f g ⟨hf, h⟩ ⟨hg, j⟩
    exact ⟨D.space.add_mem hf hg, fun k hk x =>
      ⟨congrArg₂ (· + ·) (h k hk x).1 (j k hk x).1,
       congrArg₂ (· + ·) (h k hk x).2 (j k hk x).2⟩⟩
  smul_mem' := by
    rintro a f ⟨hf, h⟩
    exact ⟨D.space.smul_mem a hf, fun k hk x =>
      ⟨congrArg (a • ·) (h k hk x).1, congrArg (a • ·) (h k hk x).2⟩⟩

/-- Local automorphisms, taken to be identities when no symmetry is imposed. -/
abbrev Symmetries (F : Type) [Field F] [NumberField F]
    (G : GroupScheme (Spec (CommRingCat.of F))) [IsAffine G.X.left] :=
  ∀ v : Place F, PlaceGroupPoints F G v ≃ₜ* PlaceGroupPoints F G v

/-- Invariance under changing a single component, separately at every place. -/
def symmetric (σ : Symmetries F G) : Submodule ℂ (A → ℂ) where
  carrier := {f | f ∈ D.space ∧ ∀ (v : Place F) (x y : A),
    atPlace F G v y = σ v (atPlace F G v x) →
    (∀ w : Place F, w ≠ v → atPlace F G w y = atPlace F G w x) → f y = f x}
  zero_mem' := ⟨D.space.zero_mem, fun _ _ _ _ _ => rfl⟩
  add_mem' := by
    rintro f g ⟨hf, h⟩ ⟨hg, j⟩
    exact ⟨D.space.add_mem hf hg, fun v x y e t => congrArg₂ (· + ·) (h v x y e t) (j v x y e t)⟩
  smul_mem' := by
    rintro a f ⟨hf, h⟩
    exact ⟨D.space.smul_mem a hf, fun v x y e t => congrArg (a • ·) (h v x y e t)⟩

end HeckeData
end Langlands.Stabilization.Global
