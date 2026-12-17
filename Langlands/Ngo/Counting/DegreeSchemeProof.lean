import Langlands.Ngo.Counting.DegreeScheme
import Langlands.Ngo.Counting.DegreeNeutralProof
import Langlands.Ngo.Counting.CompactTranslationProof
import Langlands.Ngo.Counting.DegreeGeometricProof
import Langlands.Ngo.Counting.ComponentAverage
import Langlands.GroupScheme.FiniteFieldTorsorPoint.PointComponentsProof
import Langlands.Ngo.Counting.GeometricCompactProof
import Langlands.Representation.Finite.CharacterTraceSumProof

/-! # The character trace formula for all positive powers of Frobenius -/

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Ngo.Counting

open Langlands.GroupScheme GaloisPoint Langlands.FiniteCharacter

universe u

section Graded

variable {K : Type*} [Field K] {V : ℤ → Type*} [∀ i, AddCommGroup (V i)] [∀ i, Module K (V i)]

/-- Compute a finitely supported alternating trace on a finite set of degrees. -/
private theorem alternatingTraceOn (s : Finset ℤ) (hs : ∀ i ∉ s, Subsingleton (V i))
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

/-- Restrict the original automorphisms once, and compute the alternating trace
of every power by averaging the twisted traces on the ambient spaces. -/
private theorem gradedPowerProjection [CharZero K] [∀ i, FiniteDimensional K (V i)]
    {B : Type*} [Group B] [Fintype B] (s : Finset ℤ) (hs : ∀ i ∉ s, Subsingleton (V i))
    (ρ : ∀ i, Representation K B (V i)) (κ : B →* Kˣ) (σ : B ≃* B)
    (F : ∀ i, V i ≃ₗ[K] V i) (hκ : ∀ b, κ (σ b) = κ b)
    (hF : ∀ i b v, F i (ρ i b v) = ρ i (σ b) (F i v))
    (W : ∀ i, Submodule K (V i)) (hW : ∀ i, W i = space (ρ i) κ) :
    ∃ R : ∀ i, W i ≃ₗ[K] W i, (∀ i v, (R i v).val = F i v.val) ∧
      ∀ n : ℕ, (∑ b, (κ b : K) * ∑ᶠ i : ℤ, (i.negOnePow : ℤ) •
        LinearMap.trace K _ (ρ i b⁻¹ * (F i).toLinearMap ^ n)) / (Nat.card B : K) =
      ∑ᶠ i : ℤ, (i.negOnePow : ℤ) • LinearMap.trace K _ ((R i).toLinearMap ^ n) := by
  have hsub : ∀ i ∉ s, Subsingleton (W i) := by
    intro i hi
    have := hs i hi
    infer_instance
  obtain rfl : W = fun i => space (ρ i) κ := funext hW
  refine ⟨fun i => restrict (ρ i) κ σ (F i) hκ (hF i), fun i v => rfl, ?_⟩
  intro n
  rw [alternatingTraceOn s hsub]
  simp_rw [alternatingTraceOn s hs]
  exact (alternatingTraceSum_restrict (V := fun i : s => V i)
    (fun i => ρ i) κ σ (fun i => F i) (fun i => hF i) (fun i => i.val.natAbs) hκ n).symm

end Graded

/-- A single restriction of geometric Frobenius computes the normalized
character masses of the twist groupoids in all positive degrees. -/
theorem degreeScheme : DegreeSchemeStatement.{u} := by
  classical
  intro ℓ _ k _ _ _ _ _ _ G _ hG X _ _ _ a
  let := geometricAction k G a
  let c := componentProjection k G
  let σ := geometricFrobeniusOnPoints k G.toGrp
  let τ : Equiv.Perm _ := pointFrobenius k X
  obtain ⟨hc, hB, _, α, _, hα, _⟩ := pointComponents k G
  have := hB hG
  let := Fintype.ofFinite (componentGroup k G)
  obtain ⟨t, ht⟩ := hc.hasRightInverse
  let φ := α (FiniteField.geometricFrobenius k (AlgebraicClosure k))
  have hφ (p : geometricPoints k G) : c (σ p) = φ (c p) := hα _ p
  have hpow (n : ℕ) (p : geometricPoints k G) : c ((σ ^ n) p) = (φ ^ n) (c p) := by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ', pow_succ' φ, MulAut.mul_apply, hφ, ih, MulAut.mul_apply]
  -- The count for each lift gives the finiteness needed for the component average.
  have average (n : ℕ) (hn : 0 < n) :=
    componentAverage.{u,u,u,0} _ _ (σ ^ n) (τ ^ n) (degreeAction k G a n)
      _ (φ ^ n) c (hpow n) t ht (degreeNeutral k G n hn).1 (degreeNeutral k G n hn).2.1
      (fun b => (degreeGeometric ℓ k G X a (t b) n hn).1)
  choose hf hav using average
  refine ⟨hf, ?_⟩
  intro κ hκ
  have hinv (b : componentGroup k G) : κ (φ b) = κ b := by
    obtain ⟨p, rfl⟩ := hc b
    exact (congrArg κ (hφ p).symm).trans (hκ p)
  have hinvPow (n : ℕ) (b : componentGroup k G) : κ ((φ ^ n) b) = κ b := by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ', MulAut.mul_apply, hinv, ih]
  -- Use the action of Frobenius over k to obtain the restrictions before fixing n.
  let Y := (geometricBaseChange k (AlgebraicClosure k)).obj X
  let V : ℤ → Type (u + 1) := fun i => compactGroup ℓ Y i
  obtain ⟨hfin, ⟨s, hs⟩, _⟩ := geometricCompact ℓ (AlgebraicClosure k) Y
  let F : ∀ i, V i ≃ₗ[PadicAlgCl ℓ] V i := fun i =>
    LinearEquiv.ofBijective (compactFrobenius ℓ X i) (compactTranslationAction ℓ k G X a i).1
  choose ρ hρ using fun i => (compactTranslationAction ℓ k G X a i).2
  have hF (i : ℤ) (b : componentGroup k G) (v : V i) :
      F i (ρ i b v) = ρ i (φ b) (F i v) := by
    obtain ⟨p, rfl⟩ := hc b
    have e := (hρ i p).2
    rw [hφ p] at e
    exact LinearMap.congr_fun e v
  have hW (i : ℤ) : compactCharacterSpace ℓ k G a (κ.comp c) i = space (ρ i) κ := by
    refine Eq.trans ?_ (hc.iInf_comp fun b => (ρ i b).eigenspace (κ b : PadicAlgCl ℓ))
    exact iInf_congr fun p => congrArg (fun A : Module.End (PadicAlgCl ℓ) (V i) =>
      A.eigenspace (κ (c p) : PadicAlgCl ℓ)) (hρ i p).1.symm
  obtain ⟨R, hR, htrace⟩ := gradedPowerProjection (V := V) s hs ρ κ φ F hinv hF
    (compactCharacterSpace ℓ k G a (κ.comp c)) hW
  refine ⟨R, hR, ?_⟩
  intro n hn
  refine (hav n hn (PadicAlgCl ℓ) κ (hinvPow n)).trans (Eq.trans ?_ (htrace n))
  refine congrArg (· / (Nat.card (componentGroup k G) : PadicAlgCl ℓ))
    (Finset.sum_congr rfl fun b _ => congrArg ((κ b : PadicAlgCl ℓ) * ·) ?_)
  refine (degreeGeometric ℓ k G X a (t b) n hn).2.trans (finsum_congr fun i => ?_)
  have e := (hρ i (t b)⁻¹).1
  rw [map_inv, ht b] at e
  rw [← e]
  rfl

end Langlands.Ngo.Counting
