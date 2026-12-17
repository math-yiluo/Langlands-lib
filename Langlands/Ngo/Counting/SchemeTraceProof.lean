import Langlands.Ngo.Counting.SchemeTrace
import Langlands.Ngo.Counting.CompactTranslationProof
import Langlands.Ngo.Counting.GeometricCountProof
import Langlands.Ngo.Counting.GeometricCompactProof
import Langlands.Ngo.Counting.SchemeAverageProof
import Langlands.Representation.Finite.CharacterTraceSumProof

/-! # Frobenius traces on the character spaces of a scheme action -/

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Ngo.Counting

open Langlands.GroupScheme GaloisPoint Langlands.FiniteCharacter

universe u

section Graded

variable {K : Type*} [Field K] {V : ℤ → Type*} [∀ i, AddCommGroup (V i)] [∀ i, Module K (V i)]

/-- Compute a finitely supported alternating trace on a finite set of degrees. -/
private theorem trace_on_degrees (s : Finset ℤ) (hs : ∀ i ∉ s, Subsingleton (V i))
    (T : ∀ i, Module.End K (V i)) :
    (∑ᶠ i : ℤ, (i.negOnePow : ℤ) • LinearMap.trace K _ (T i)) =
      ∑ i : s, (-1 : K) ^ i.val.natAbs * LinearMap.trace K _ (T i) := by
  have h : Function.support (fun i : ℤ => (i.negOnePow : ℤ) • LinearMap.trace K _ (T i)) ⊆
      (s : Set ℤ) := by
    intro i hi
    by_contra hn
    have := hs i hn
    apply hi
    simp only [Subsingleton.elim (T i) 0, map_zero, smul_zero]
  rw [finsum_eq_sum_of_support_subset _ h, ← Finset.sum_coe_sort]
  simp only [zsmul_eq_mul, Int.coe_negOnePow]

/-- The component projector on a graded representation, expressed on any
family of subspaces identified with the simultaneous character spaces. -/
private theorem graded_projection [CharZero K] [∀ i, FiniteDimensional K (V i)]
    {B : Type*} [Group B] [Fintype B] (s : Finset ℤ) (hs : ∀ i ∉ s, Subsingleton (V i))
    (ρ : ∀ i, Representation K B (V i)) (κ : B →* Kˣ) (σ : B ≃* B)
    (F : ∀ i, V i ≃ₗ[K] V i) (hκ : ∀ b, κ (σ b) = κ b)
    (hF : ∀ i b v, F i (ρ i b v) = ρ i (σ b) (F i v))
    (W : ∀ i, Submodule K (V i)) (hW : ∀ i, W i = space (ρ i) κ) :
    ∃ R : ∀ i, W i ≃ₗ[K] W i, (∀ i v, (R i v).val = F i v.val) ∧
      (∑ b, (κ b : K) * ∑ᶠ i : ℤ, (i.negOnePow : ℤ) •
        LinearMap.trace K _ (ρ i b⁻¹ * (F i).toLinearMap)) / (Nat.card B : K) =
      ∑ᶠ i : ℤ, (i.negOnePow : ℤ) • LinearMap.trace K _ (R i).toLinearMap := by
  have hsub : ∀ i ∉ s, Subsingleton (W i) := by
    intro i hi
    have := hs i hi
    infer_instance
  obtain rfl : W = fun i => space (ρ i) κ := funext hW
  refine ⟨fun i => restrict (ρ i) κ σ (F i) hκ (hF i), fun i v => rfl, ?_⟩
  have hproj := alternatingTraceSum_restrict (V := fun i : s => V i)
    (fun i => ρ i) κ σ (fun i => F i) (fun i => hF i) (fun i => i.val.natAbs) hκ 1
  rw [trace_on_degrees s hsub]
  simp only [LinearAlgebra.powerTraceSum, pow_one] at hproj
  simp_rw [trace_on_degrees s hs]
  exact hproj.symm

end Graded

/-- Project the component average of the twisted point counts. -/
theorem schemeTrace : SchemeTraceStatement.{u} := by
  intro ℓ _ k _ _ _ _ _ _ G _ _ X _ _ _ a
  let := geometricAction k G a
  let c := componentProjection k G
  let σ := geometricFrobeniusOnPoints k G.toGrp
  obtain ⟨_, f, h, hav⟩ := schemeAverage.{u,0} k G X a
  let := f
  refine ⟨h, ?_⟩
  intro κ hκ
  obtain ⟨hc, _, _, α, _, hα, _⟩ := pointComponents k G
  obtain ⟨t, ht⟩ := hc.hasRightInverse
  let τ := α (FiniteField.geometricFrobenius k (AlgebraicClosure k))
  have hτ (p : geometricPoints k G) : c (σ p) = τ (c p) := hα _ p
  have hκ' (b : componentGroup k G) : κ (τ b) = κ b := by
    obtain ⟨p, rfl⟩ := hc b
    exact (congrArg κ (hτ p).symm).trans (hκ p)
  let Y := (geometricBaseChange k (AlgebraicClosure k)).obj X
  let V : ℤ → Type (u + 1) := fun i => compactGroup ℓ Y i
  obtain ⟨hfin, ⟨s, hs⟩, _⟩ := geometricCompact ℓ (AlgebraicClosure k) Y
  let F : ∀ i, V i ≃ₗ[PadicAlgCl ℓ] V i := fun i =>
    LinearEquiv.ofBijective (compactFrobenius ℓ X i) (compactTranslationAction ℓ k G X a i).1
  choose ρ hρ using fun i => (compactTranslationAction ℓ k G X a i).2
  have hF (i : ℤ) (b : componentGroup k G) (v : V i) :
      F i (ρ i b v) = ρ i (τ b) (F i v) := by
    obtain ⟨p, rfl⟩ := hc b
    have e := (hρ i p).2
    rw [hτ p] at e
    exact LinearMap.congr_fun e v
  have hW (i : ℤ) : compactCharacterSpace ℓ k G a (κ.comp c) i = space (ρ i) κ := by
    refine Eq.trans ?_ (hc.iInf_comp fun b => (ρ i b).eigenspace (κ b : PadicAlgCl ℓ))
    exact iInf_congr fun p => congrArg (fun A : Module.End (PadicAlgCl ℓ) (V i) =>
      A.eigenspace (κ (c p) : PadicAlgCl ℓ)) (hρ i p).1.symm
  obtain ⟨R, hR, htrace⟩ := graded_projection (V := V) s hs ρ κ τ F hκ' hF
    (compactCharacterSpace ℓ k G a (κ.comp c)) hW
  refine ⟨R, hR, (hav t ht (PadicAlgCl ℓ) κ hκ).trans (Eq.trans ?_ htrace)⟩
  refine congrArg (· / (Nat.card (componentGroup k G) : PadicAlgCl ℓ))
    (Finset.sum_congr rfl fun b _ => congrArg ((κ b : PadicAlgCl ℓ) * ·) ?_)
  refine (geometricCount ℓ k G X a (t b)).2.trans (finsum_congr fun i => ?_)
  have e := (hρ i (t b)⁻¹).1
  rw [map_inv, ht b] at e
  rw [← e]
  rfl

end Langlands.Ngo.Counting
