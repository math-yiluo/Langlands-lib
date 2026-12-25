import Langlands.Stabilization.Global.PlaceTests

/-! # Slicing and multiplying adelic tests -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Classical
open Langlands.Global Langlands.Global.AdelicGroupPoints

namespace Langlands.Stabilization.Global
open HeckeData

variable {F : Type} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left]

theorem HeckeData.multiplyAt_apply (v : Place F) (f : PlaceGroupPoints F G v → ℂ)
    (g : awayKernel F G {v} → ℂ) (x : PlaceGroupPoints F G v) (y : awayKernel F G {v}) :
    multiplyAt v f g (ofPlace F G v x * y.val) = f x * g y := by
  have hx : atPlace F G v (ofPlace F G v x * y.val) = x := by
    rw [map_mul, atPlace_ofPlace_same, y.property v (Finset.mem_singleton_self v), mul_one]
  have hy : awayPart v (ofPlace F G v x * y.val) = y := by
    apply Subtype.ext
    change (ofPlace F G v (atPlace F G v _))⁻¹ * (ofPlace F G v x * y.val) = y.val
    rw [hx, inv_mul_cancel_left]
  rw [multiplyAt, hx, hy]

private theorem slices (D : HeckeData F G) (σ : Symmetries F G) (v : Place F)
    (h : ∀ (p q : D.symmetric σ) (x : PlaceGroupPoints F G v) (y : awayKernel F G {v}),
      multiplyAt v (fun a => p.val (ofPlace F G v a * y.val))
        (fun b => q.val (ofPlace F G v x * b.val)) ∈ D.symmetric σ) : D.Splits σ v := by
  intro f hf g hg
  induction hf using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨p, y, rfl⟩ := hf
    induction hg using Submodule.span_induction with
    | mem g hg =>
      obtain ⟨q, x, rfl⟩ := hg
      exact h p q x y
    | zero =>
      unfold multiplyAt
      simp only [Pi.zero_apply, mul_zero]
      exact (D.symmetric σ).zero_mem
    | add a b _ _ ha hb =>
      unfold multiplyAt
      simpa only [multiplyAt, Pi.add_def, mul_add] using (D.symmetric σ).add_mem ha hb
    | smul c a _ ha =>
      unfold multiplyAt
      simpa only [multiplyAt, Pi.smul_def, mul_smul_comm] using (D.symmetric σ).smul_mem c ha
  | zero =>
    unfold multiplyAt
    simp only [Pi.zero_apply, zero_mul]
    exact (D.symmetric σ).zero_mem
  | add a b _ _ ha hb =>
    unfold multiplyAt
    simpa only [multiplyAt, Pi.add_def, add_mul] using (D.symmetric σ).add_mem ha hb
  | smul c a _ ha =>
    unfold multiplyAt
    simpa only [multiplyAt, Pi.smul_def, smul_mul_assoc] using (D.symmetric σ).smul_mem c ha

theorem placeTests : PlaceTestsStatement := by
  intro F _ _ G _ D σ v
  refine ⟨⟨?_, slices D σ v⟩, ?_, fun _ _ _ _ _ => multiplyAt_apply ..⟩
  · intro h p q x y
    exact h _ (Submodule.subset_span ⟨p, y, rfl⟩) _ (Submodule.subset_span ⟨q, x, rfl⟩)
  intro f g h
  constructor
  · intro hg
    obtain ⟨y, hy⟩ := Function.ne_iff.mp hg
    change g y ≠ 0 at hy
    have hs : (fun x => multiplyAt v f g (ofPlace F G v x * y.val)) ∈ D.localTests σ v :=
      Submodule.subset_span ⟨⟨_, h⟩, y, rfl⟩
    have eq : (g y)⁻¹ • (fun x => multiplyAt v f g (ofPlace F G v x * y.val)) = f := by
      funext x
      rw [Pi.smul_apply, multiplyAt_apply, smul_eq_mul, mul_comm (f x), inv_mul_cancel_left₀ hy]
    exact eq ▸ (D.localTests σ v).smul_mem (g y)⁻¹ hs
  · intro hf
    obtain ⟨x, hx⟩ := Function.ne_iff.mp hf
    change f x ≠ 0 at hx
    have hs : (fun y : awayKernel F G {v} => multiplyAt v f g (ofPlace F G v x * y.val)) ∈
        D.awayTests σ v := Submodule.subset_span ⟨⟨_, h⟩, x, rfl⟩
    have eq : (f x)⁻¹ • (fun y : awayKernel F G {v} =>
        multiplyAt v f g (ofPlace F G v x * y.val)) = g := by
      funext y
      rw [Pi.smul_apply, multiplyAt_apply, smul_eq_mul, inv_mul_cancel_left₀ hx]
    exact eq ▸ (D.awayTests σ v).smul_mem (f x)⁻¹ hs

end Langlands.Stabilization.Global
