import Langlands.Algebra.ParabolicLieCoinduction
import Langlands.Algebra.LieEnvelopingEquiv
import Langlands.Algebra.UniversalEnvelopingSymmetrization
import Langlands.Representation.Archimedean.EnvelopingInduction

/-! # Restriction of algebraic coinduction to a compact enveloping algebra -/

set_option autoImplicit false

noncomputable section

namespace Langlands.Algebra

open UniversalEnvelopingAlgebra
open Langlands.Algebra.UniversalEnveloping (word)
open Langlands.Archimedean.InfinitesimalCharacter (envInduction)

attribute [local instance 100] LieRing.ofAssociativeRing

variable {g l E : Type*} [LieRing g] [LieAlgebra ℂ g] [LieRing l] [LieAlgebra ℂ l]
  [AddCommGroup E] [Module ℂ E]

local notation "U" => UniversalEnvelopingAlgebra ℂ

variable (j : l →ₗ⁅ℂ⁆ g) (N K : LieSubalgebra ℂ g)

private def leftGenerator : l ⊕ N → g :=
  Sum.elim j Subtype.val

private def leftWord (w : List (l ⊕ N)) : U g :=
  word ℂ g (w.map (leftGenerator j N))

private theorem leftWord_nil : leftWord j N [] = 1 := rfl

private theorem leftWord_cons (a : l ⊕ N) (w : List (l ⊕ N)) :
    leftWord j N (a :: w) = ι ℂ (leftGenerator j N a) * leftWord j N w :=
  rfl

private def leftWordSpan : Submodule ℂ (U g) :=
  Submodule.span ℂ {u | ∃ (w : List (l ⊕ N)) (k : U K),
    u = leftWord j N w * LieEnvelopingEquiv.map K.incl k}

local notation "S" => leftWordSpan j N K

private theorem leftWord_mem (w : List (l ⊕ N)) (k : U K) :
    leftWord j N w * LieEnvelopingEquiv.map K.incl k ∈ S :=
  Submodule.subset_span ⟨w, k, rfl⟩

private theorem leftGenerator_mul_mem (a : l ⊕ N) (u : U g) (hu : u ∈ S) :
    ι ℂ (leftGenerator j N a) * u ∈ S := by
  have hle : S ≤ (S).comap (LinearMap.mulLeft ℂ (ι ℂ (leftGenerator j N a))) := by
    rw [leftWordSpan, Submodule.span_le]
    rintro _ ⟨w, k, rfl⟩
    change ι ℂ (leftGenerator j N a) * (leftWord j N w * LieEnvelopingEquiv.map K.incl k) ∈ S
    rw [← mul_assoc, ← leftWord_cons]
    exact leftWord_mem j N K _ _
  exact hle hu

private theorem compact_mul_leftWord_mem
    (hdec : ∀ X : g, ∃ (Y : l) (Z : N) (T : K), X = j Y + (Z : g) + (T : g))
    (w : List (l ⊕ N)) (k : U K) (T : K) :
    ι ℂ (T : g) * (leftWord j N w * LieEnvelopingEquiv.map K.incl k) ∈ S := by
  induction w generalizing T with
  | nil =>
    rw [leftWord_nil, one_mul]
    change ι ℂ (K.incl T) * LieEnvelopingEquiv.map K.incl k ∈ S
    rw [← LieEnvelopingEquiv.map_generator K.incl T, ← map_mul]
    simpa only [leftWord_nil, one_mul] using leftWord_mem j N K [] (ι ℂ T * k)
  | cons a w ih =>
    let b := leftWord j N w * LieEnvelopingEquiv.map K.incl k
    have hb : b ∈ S := leftWord_mem j N K w k
    have hbr := (ι ℂ (L := g)).map_lie (T : g) (leftGenerator j N a)
    rw [Ring.lie_def] at hbr
    have he :
        ι ℂ (T : g) * (ι ℂ (leftGenerator j N a) * b) =
          ι ℂ (leftGenerator j N a) * (ι ℂ (T : g) * b) +
            ι ℂ ⁅(T : g), leftGenerator j N a⁆ * b := by
      rw [hbr, sub_mul]
      simp only [mul_assoc]
      abel
    rw [leftWord_cons, mul_assoc]
    change ι ℂ (T : g) * (ι ℂ (leftGenerator j N a) * b) ∈ S
    rw [he]
    apply (S).add_mem (leftGenerator_mul_mem j N K a _ (ih T))
    obtain ⟨Y, Z, W, h⟩ := hdec ⁅(T : g), leftGenerator j N a⁆
    rw [h, map_add, map_add, add_mul, add_mul]
    exact (S).add_mem ((S).add_mem (leftGenerator_mul_mem j N K (Sum.inl Y) b hb)
      (leftGenerator_mul_mem j N K (Sum.inr Z) b hb)) (ih W)

private theorem leftWordSpan_eq_top
    (hdec : ∀ X : g, ∃ (Y : l) (Z : N) (T : K), X = j Y + (Z : g) + (T : g)) :
    S = ⊤ := by
  have hk (T : K) (u : U g) (hu : u ∈ S) : ι ℂ (T : g) * u ∈ S := by
    have hle : S ≤ (S).comap (LinearMap.mulLeft ℂ (ι ℂ (T : g))) := by
      rw [leftWordSpan, Submodule.span_le]
      rintro _ ⟨w, k, rfl⟩
      exact compact_mul_leftWord_mem j N K hdec w k T
    exact hle hu
  have hgen (X : g) (u : U g) (hu : u ∈ S) : ι ℂ X * u ∈ S := by
    obtain ⟨Y, Z, T, rfl⟩ := hdec X
    rw [map_add, map_add, add_mul, add_mul]
    exact (S).add_mem ((S).add_mem (leftGenerator_mul_mem j N K (Sum.inl Y) u hu)
      (leftGenerator_mul_mem j N K (Sum.inr Z) u hu)) (hk T u hu)
  have hmul (a u : U g) (hu : u ∈ S) : a * u ∈ S := by
    induction a using envInduction generalizing u with
    | algebraMap c => rw [← Algebra.smul_def]; exact (S).smul_mem c hu
    | ι X => exact hgen X u hu
    | add a b ha hb => rw [add_mul]; exact (S).add_mem (ha u hu) (hb u hu)
    | mul a b ha hb => rw [mul_assoc]; exact ha _ (hb _ hu)
  apply top_unique
  intro u _
  have hone : (1 : U g) ∈ S := by simpa [leftWord_nil] using leftWord_mem j N K [] 1
  simpa only [mul_one] using hmul u 1 hone

/-- Restriction of a coinduced linear map to the compact enveloping algebra. -/
def parabolicCoinductionRestriction (σ : l →ₗ⁅ℂ⁆ Module.End ℂ E) :
    parabolicCoinduction j N σ →ₗ[ℂ] (U K →ₗ[ℂ] E) where
  toFun f := f.1.comp (LieEnvelopingEquiv.map K.incl).toLinearMap
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- In a Levi, positive, and compact Lie algebra sum, a coinduced vector
is determined by its restriction to the compact enveloping algebra. -/
theorem parabolicCoinduction_restrict_injective
    (σ : l →ₗ⁅ℂ⁆ Module.End ℂ E)
    (hdec : ∀ X : g, ∃ (Y : l) (Z : N) (T : K), X = j Y + (Z : g) + (T : g)) :
    Function.Injective (parabolicCoinductionRestriction j N K σ) := by
  intro f w he
  let D := f - w
  suffices hD : D = 0 by exact sub_eq_zero.mp hD
  have hword (v : List (l ⊕ N)) (k : U K) :
      D.1 (leftWord j N v * LieEnvelopingEquiv.map K.incl k) = 0 := by
    induction v with
    | nil =>
      rw [leftWord_nil, one_mul]
      exact sub_eq_zero.mpr (DFunLike.congr_fun he k)
    | cons a v ih =>
      rw [leftWord_cons, mul_assoc]
      cases a with
      | inl a =>
        rw [show leftGenerator j N (Sum.inl a) = j a from rfl, D.2.1 a, ih, map_zero]
      | inr a => exact D.2.2 a _
  have hle : S ≤ LinearMap.ker D.1 := by
    rw [leftWordSpan, Submodule.span_le]
    rintro _ ⟨v, k, rfl⟩
    exact hword v k
  apply Subtype.ext
  apply LinearMap.ext
  intro u
  exact (leftWordSpan_eq_top j N K hdec ▸ hle) Submodule.mem_top

end Langlands.Algebra
