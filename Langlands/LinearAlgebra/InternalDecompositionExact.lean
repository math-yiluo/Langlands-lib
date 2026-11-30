import Mathlib.Algebra.DirectSum.Module
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Exactness of compatible internal decompositions

Let `0 → A → B → C → 0` be a short exact sequence of vector spaces, given by an injective
`i : A → B` and a surjective `q : B → C` with `range i = ker q`, and let `WA`, `WB`, `WC` be
families of subspaces indexed by the same type, carried into each other by `i` and `q`.

* If `WA` spans `A` and `WB` is independent, then `i` carries `WA μ` onto `WB μ ∩ range i`.
* If `WB` spans `B` and `WC` is independent, then `q` carries `WB μ` onto `WC μ`.

So when `WA` spans `A`, `WB` spans `B`, and `WB` and `WC` are independent, each
`0 → WA μ → WB μ → WC μ → 0` is exact; if moreover `B` is finite-dimensional, the dimensions
add. Spanning of `B` cannot be dropped from the second item: with `A = 0`, `B = C`, `q` the
identity, `WB μ = 0` and `WC μ = C` for a single index `μ`, all other hypotheses hold and
`q (WB μ) ≠ WC μ` as soon as `C ≠ 0`. Given the additivity of the dimensions, a weighted sum
of them is additive when `WA` and `WC` have finitely many nonzero members.

The proof of each item splits a vector `x` of the source as `x₁ + x₂` with `x₁` in the `μ`-th
member and `x₂` in the sum of the other members, and uses independence in the target to see
that the image of `x₂` vanishes when the image of `x` lies in the `μ`-th member.
-/

namespace Langlands.InternalDecompositionExact

open Module

variable {k A B C ι : Type*} [Field k] [AddCommGroup A] [Module k A] [AddCommGroup B]
  [Module k B] [AddCommGroup C] [Module k C]

theorem exists_add_of_iSup_eq_top {W : ι → Submodule k A} (hW : iSup W = ⊤) (μ : ι) (x : A) :
    ∃ x₁ ∈ W μ, ∃ x₂ ∈ ⨆ (ν) (_ : ν ≠ μ), W ν, x₁ + x₂ = x := by
  have hx : x ∈ W μ ⊔ ⨆ (ν) (_ : ν ≠ μ), W ν := by
    rw [← iSup_split_single, hW]
    exact Submodule.mem_top
  exact Submodule.mem_sup.1 hx

theorem map_iSup_ne_le {WA : ι → Submodule k A} {WB : ι → Submodule k B} (f : A →ₗ[k] B)
    (hf : ∀ μ, (WA μ).map f ≤ WB μ) (μ : ι) :
    (⨆ (ν) (_ : ν ≠ μ), WA ν).map f ≤ ⨆ (ν) (_ : ν ≠ μ), WB ν := by
  rw [Submodule.map_le_iff_le_comap]
  exact iSup₂_le fun ν hν => (Submodule.map_le_iff_le_comap.1 (hf ν)).trans
    (Submodule.comap_mono (le_iSup₂ (f := fun ν (_ : ν ≠ μ) => WB ν) ν hν))

/-- The image of a member of a spanning family, inside an independent compatible family, is
the intersection of the corresponding member with the range. -/
theorem map_eq_inf_range {WA : ι → Submodule k A} {WB : ι → Submodule k B} (i : A →ₗ[k] B)
    (hAB : ∀ μ, (WA μ).map i ≤ WB μ) (hA : iSup WA = ⊤) (hB : iSupIndep WB) (μ : ι) :
    (WA μ).map i = WB μ ⊓ LinearMap.range i := by
  refine le_antisymm (le_inf (hAB μ) (LinearMap.map_le_range)) ?_
  rintro b ⟨hb, ⟨a, rfl⟩⟩
  obtain ⟨a₁, ha₁, a₂, ha₂, rfl⟩ := exists_add_of_iSup_eq_top hA μ a
  have h1 : i a₁ ∈ WB μ := hAB μ (Submodule.mem_map_of_mem ha₁)
  have h2 : i a₂ ∈ ⨆ (ν) (_ : ν ≠ μ), WB ν := map_iSup_ne_le i hAB μ (Submodule.mem_map_of_mem ha₂)
  have h3 : i a₂ ∈ WB μ := by
    have := sub_mem (SetLike.mem_coe.1 hb) h1
    rwa [map_add, add_sub_cancel_left] at this
  have h0 : i a₂ = 0 := Submodule.disjoint_def.1 (hB μ) _ h3 h2
  rw [map_add, h0, add_zero]
  exact Submodule.mem_map_of_mem ha₁

/-- A surjection carries a member of a spanning family onto the corresponding member of an
independent compatible family. -/
theorem map_eq_of_surjective {WB : ι → Submodule k B} {WC : ι → Submodule k C} (q : B →ₗ[k] C)
    (hBC : ∀ μ, (WB μ).map q ≤ WC μ) (hq : Function.Surjective q) (hB : iSup WB = ⊤)
    (hC : iSupIndep WC) (μ : ι) : (WB μ).map q = WC μ := by
  refine le_antisymm (hBC μ) fun c hc => ?_
  obtain ⟨b, rfl⟩ := hq c
  obtain ⟨b₁, hb₁, b₂, hb₂, rfl⟩ := exists_add_of_iSup_eq_top hB μ b
  have h1 : q b₁ ∈ WC μ := hBC μ (Submodule.mem_map_of_mem hb₁)
  have h2 : q b₂ ∈ ⨆ (ν) (_ : ν ≠ μ), WC ν := map_iSup_ne_le q hBC μ (Submodule.mem_map_of_mem hb₂)
  have h3 : q b₂ ∈ WC μ := by
    have := sub_mem hc h1
    rwa [map_add, add_sub_cancel_left] at this
  have h0 : q b₂ = 0 := Submodule.disjoint_def.1 (hC μ) _ h3 h2
  rw [map_add, h0, add_zero]
  exact Submodule.mem_map_of_mem hb₁

/-- Dimensions of the members add along a short exact sequence. -/
theorem finrank_eq_add [FiniteDimensional k B] {WA : ι → Submodule k A}
    {WB : ι → Submodule k B} {WC : ι → Submodule k C} (i : A →ₗ[k] B) (q : B →ₗ[k] C)
    (hi : Function.Injective i) (hq : Function.Surjective q)
    (hexact : LinearMap.range i = LinearMap.ker q)
    (hAB : ∀ μ, (WA μ).map i ≤ WB μ) (hBC : ∀ μ, (WB μ).map q ≤ WC μ)
    (hA : iSup WA = ⊤) (hB : iSupIndep WB) (hB' : iSup WB = ⊤) (hC : iSupIndep WC) (μ : ι) :
    finrank k (WB μ) = finrank k (WA μ) + finrank k (WC μ) := by
  have hrn := LinearMap.finrank_range_add_finrank_ker (q.domRestrict (WB μ))
  rw [LinearMap.range_domRestrict, map_eq_of_surjective q hBC hq hB' hC μ] at hrn
  have hker : finrank k (LinearMap.ker (q.domRestrict (WB μ))) = finrank k (WA μ) := by
    rw [← Submodule.finrank_map_subtype_eq, LinearMap.ker_domRestrict, Submodule.map_comap_subtype,
      ← hexact, ← map_eq_inf_range i hAB hA hB μ]
    exact (Submodule.equivMapOfInjective i hi (WA μ)).finrank_eq.symm
  omega

/-- A weighted sum of the dimensions of the members is additive along a short exact sequence,
when the outer families have finitely many nonzero members. -/
theorem finsum_mul_finrank_eq_add {R : Type*} [CommSemiring R] (c : ι → R)
    {WA : ι → Submodule k A} {WB : ι → Submodule k B} {WC : ι → Submodule k C}
    (hfinA : {μ | WA μ ≠ ⊥}.Finite) (hfinC : {μ | WC μ ≠ ⊥}.Finite)
    (hrank : ∀ μ, finrank k (WB μ) = finrank k (WA μ) + finrank k (WC μ)) :
    ∑ᶠ μ, c μ * (finrank k (WB μ) : R) =
      ∑ᶠ μ, c μ * (finrank k (WA μ) : R) + ∑ᶠ μ, c μ * (finrank k (WC μ) : R) := by
  simp_rw [hrank, Nat.cast_add, mul_add]
  refine finsum_add_distrib ?_ ?_
  · refine hfinA.subset fun μ hμ => ?_
    by_contra h
    have h' : WA μ = ⊥ := not_not.1 h
    exact hμ (by simp only; rw [h', finrank_bot, Nat.cast_zero, mul_zero])
  · refine hfinC.subset fun μ hμ => ?_
    by_contra h
    have h' : WC μ = ⊥ := not_not.1 h
    exact hμ (by simp only; rw [h', finrank_bot, Nat.cast_zero, mul_zero])

end Langlands.InternalDecompositionExact
