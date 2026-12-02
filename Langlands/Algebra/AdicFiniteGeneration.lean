import Langlands.AnthropicFLT.P2M.Sol.S_IsAdicComplete_of_module_finite
import Mathlib.NumberTheory.Padics.PadicIntegers

/-!
# Finite generation of adically separated modules

Let `R` be a commutative ring which is precomplete for an ideal `I`, and let `M` be an
`R`-module which is `I`-adically separated. If the images of finitely many elements of `M`
generate `M / I M`, these elements generate `M` (Matsumura, *Commutative Ring Theory*,
Theorem 8.4). In particular `M` is finitely generated as soon as `M / I M` is.

`finite_of_padicInt` is the `p`-adic form used for modules over a ring `R` receiving a ring
homomorphism from `ℤ_[p]`: an `R`-module in which no nonzero element is divisible by every power
of `p`, and which is covered by finitely many classes modulo `p`, is finitely generated.
`finite_of_padicInt_of_addEquiv` checks the two hypotheses on an additively isomorphic group, and
`exists_finite_cover_of_ker` gives the second one from a homomorphism to a finite group whose
kernel consists of multiples of `p`.
-/

noncomputable section

universe u v

namespace Langlands.Algebra

open Submodule

variable {R : Type u} [CommRing R] (I : Ideal R) {M : Type v} [AddCommGroup M] [Module R M]

/-- Over a ring precomplete for `I`, a finite set which generates an `I`-adically separated
module modulo `I M` generates it (Matsumura, Theorem 8.4). -/
theorem span_eq_top_of_isHausdorff [IsPrecomplete I R] [IsHausdorff I M] {s : Set M}
    (hs : s.Finite) (h : span R s ⊔ I • ⊤ = ⊤) : span R s = ⊤ := by
  classical
  have : Fintype s := hs.fintype
  have := P2MW.S_IsAdicComplete_of_module_finite.M4cP1X1.isPrecomplete_pi I s
  let f : (s → R) →ₗ[R] M := Fintype.linearCombination R (Subtype.val : s → M)
  have hf : Function.Surjective f := by
    apply surjective_of_mkQ_comp_surjective (I := I)
    intro y
    obtain ⟨y, rfl⟩ := Submodule.mkQ_surjective _ y
    have hy : y ∈ span R s ⊔ I • ⊤ := by rw [h]; exact Submodule.mem_top
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp hy
    have ha' : a ∈ LinearMap.range f := by
      rw [Fintype.range_linearCombination, Subtype.range_coe]
      exact ha
    obtain ⟨c, rfl⟩ := ha'
    refine ⟨c, ?_⟩
    simp only [LinearMap.coe_comp, Function.comp_apply, mkQ_apply]
    rw [Submodule.Quotient.eq]
    simpa using neg_mem hb
  have hr := Fintype.range_linearCombination R (Subtype.val : s → M)
  rw [Subtype.range_coe] at hr
  rw [← hr, LinearMap.range_eq_top]
  exact hf

/-- Over a ring precomplete for `I`, an `I`-adically separated module whose reduction modulo
`I` is finitely generated is finitely generated. -/
theorem finite_of_isHausdorff [IsPrecomplete I R] [IsHausdorff I M]
    [Module.Finite R (M ⧸ (I • ⊤ : Submodule R M))] : Module.Finite R M := by
  classical
  obtain ⟨t, ht⟩ := Module.Finite.fg_top (R := R) (M := M ⧸ (I • ⊤ : Submodule R M))
  choose g hg using fun x : M ⧸ (I • ⊤ : Submodule R M) => Submodule.mkQ_surjective _ x
  refine ⟨⟨t.image g, ?_⟩⟩
  apply span_eq_top_of_isHausdorff I (Finset.finite_toSet _)
  rw [sup_comm, ← Submodule.comap_map_mkQ, Submodule.map_span, Finset.coe_image,
    ← Set.image_comp]
  have : (⇑(I • ⊤ : Submodule R M).mkQ ∘ g) = id := funext hg
  rw [this, Set.image_id, ht, Submodule.comap_top]

/-- Let `R` receive a ring homomorphism from `ℤ_[p]`. An `R`-module in which no nonzero element
is divisible by every power of `p`, and which is covered by finitely many classes modulo `p`,
is finitely generated. -/
theorem finite_of_padicInt (p : ℕ) [Fact p.Prime] (φ : ℤ_[p] →+* R)
    (hsep : ∀ x : M, (∀ n : ℕ, ∃ y : M, p ^ n • y = x) → x = 0)
    (hfin : ∃ s : Set M, s.Finite ∧ ∀ x : M, ∃ y ∈ s, ∃ z : M, x = y + p • z) :
    Module.Finite R M := by
  let : Algebra ℤ_[p] R := φ.toAlgebra
  let : Module ℤ_[p] M := Module.compHom M φ
  have : IsScalarTower ℤ_[p] R M := ⟨fun a r m => by
    change (φ a * r) • m = φ a • (r • m)
    rw [mul_smul]⟩
  have : IsPrecomplete (Ideal.span {(p : ℤ_[p])}) ℤ_[p] := by
    rw [← PadicInt.maximalIdeal_eq_span_p]
    infer_instance
  have hpow : ∀ (n : ℕ) (x : M),
      x ∈ ((Ideal.span {(p : ℤ_[p])}) ^ n • ⊤ : Submodule ℤ_[p] M) ↔ ∃ y : M, p ^ n • y = x := by
    intro n x
    rw [Ideal.span_singleton_pow, Submodule.ideal_span_singleton_smul,
      Submodule.mem_smul_pointwise_iff_exists]
    simp only [Submodule.mem_top, true_and]
    refine exists_congr fun y => ?_
    rw [← Nat.cast_pow, Nat.cast_smul_eq_nsmul]
  have : IsHausdorff (Ideal.span {(p : ℤ_[p])}) M := ⟨fun x hx => hsep x fun n => by
    have := hx n
    rw [SModEq.sub_mem, sub_zero] at this
    exact (hpow n x).mp this⟩
  obtain ⟨s, hs, hcover⟩ := hfin
  have hspan : span ℤ_[p] s = ⊤ := by
    apply span_eq_top_of_isHausdorff (Ideal.span {(p : ℤ_[p])}) hs
    rw [eq_top_iff]
    intro x _
    obtain ⟨y, hy, z, rfl⟩ := hcover x
    refine Submodule.add_mem_sup (Submodule.subset_span hy) ?_
    have h1 := (hpow 1 (p • z)).mpr ⟨z, by rw [pow_one]⟩
    rwa [pow_one] at h1
  have : Module.Finite ℤ_[p] M := ⟨⟨hs.toFinset, by rw [Set.Finite.coe_toFinset, hspan]⟩⟩
  exact Module.Finite.of_restrictScalars_finite ℤ_[p] R M

/-- The criterion `finite_of_padicInt` with its two hypotheses checked on an additive group `H`
isomorphic to `M`, where they are stated with integer multiples: an `R`-module additively
isomorphic to a group in which no nonzero element is divisible by every power of `p`, and which is
covered by finitely many classes modulo `p`, is finitely generated. -/
theorem finite_of_padicInt_of_addEquiv (p : ℕ) [Fact p.Prime] (φ : ℤ_[p] →+* R)
    {H : Type*} [AddCommGroup H] (e : M ≃+ H)
    (hsep : ∀ x : H, (∀ n : ℕ, ∃ y : H, x = ((p : ℤ) ^ n) • y) → x = 0)
    (hfin : ∃ s : Set H, s.Finite ∧ ∀ x : H, ∃ y ∈ s, ∃ z : H, x = y + (p : ℤ) • z) :
    Module.Finite R M := by
  refine finite_of_padicInt p φ (fun x hx => e.injective ?_) ?_
  · rw [map_zero]
    refine hsep (e x) fun n => ?_
    obtain ⟨y, hy⟩ := hx n
    exact ⟨e y, by rw [← hy, map_nsmul, ← Nat.cast_pow, natCast_zsmul]⟩
  · obtain ⟨s, hs, hcover⟩ := hfin
    refine ⟨e.symm '' s, hs.image _, fun x => ?_⟩
    obtain ⟨y, hy, z, hxyz⟩ := hcover (e x)
    refine ⟨e.symm y, Set.mem_image_of_mem _ hy, e.symm z, ?_⟩
    rw [natCast_zsmul] at hxyz
    rw [← map_nsmul, ← map_add, ← hxyz, AddEquiv.symm_apply_apply]

/-- A group with a homomorphism to a finite group, whose kernel consists of multiples of `p`, is
covered by finitely many classes modulo `p`: one representative for each element of the image. -/
theorem exists_finite_cover_of_ker {H G : Type*} [AddCommGroup H] [AddCommGroup G]
    [hG : Finite G] (p : ℤ) (g : H →+ G) (hker : ∀ x : H, g x = 0 → ∃ z : H, x = p • z) :
    ∃ s : Set H, s.Finite ∧ ∀ x : H, ∃ y ∈ s, ∃ z : H, x = y + p • z := by
  choose f hf using fun w : Set.range g => Set.mem_range.mp w.2
  refine ⟨Set.range f, Set.finite_range f, fun x => ⟨f ⟨g x, x, rfl⟩, Set.mem_range_self _, ?_⟩⟩
  obtain ⟨z, hz⟩ := hker (x - f ⟨g x, x, rfl⟩) (by rw [map_sub, hf]; exact sub_self _)
  exact ⟨z, by rw [← hz, add_sub_cancel]⟩

end Langlands.Algebra
