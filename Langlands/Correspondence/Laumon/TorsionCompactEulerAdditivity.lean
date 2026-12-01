import Langlands.MathlibBase
import Langlands.Correspondence.Laumon.TorsionCompactCohomologyFinite
import WeilConjectures.EtaleCohomology.PoincareDuality.IntegralDegreewise

/-!
# Additivity of the compact-support Euler characteristic with finite field coefficients

`finsum_negOnePow_finrank_homology_obj₂` proves that the Euler characteristic
`χ(K) = Σ_n (-1)^n dim H^n(K)` is additive along a distinguished triangle in the derived
category of vector spaces over a field, under finiteness hypotheses. Applied to the image under
`RΓ_c(Y_k̄, -)` of the triangle of a short exact sequence of étale sheaves,
`torsionCompactEulerCharacteristic_add` proves that `torsionCompactEulerCharacteristic` is
additive on short exact sequences of constructible sheaves of modules over a finite field.
-/

noncomputable section

universe v u

open CategoryTheory Limits Pretriangulated AlgebraicGeometry

namespace Langlands.Henniart.Laumon

section Triangle

variable {Λ : Type v} [Field Λ]

/-- In an exact sequence `A → B → C` of vector spaces with `B` finite-dimensional, the ranks of
the two maps add up to `dim B`. -/
theorem finrank_range_add_finrank_range_of_exact {S : ShortComplex (ModuleCat.{v} Λ)}
    (hS : S.Exact) [FiniteDimensional Λ S.X₂] :
    Module.finrank Λ (LinearMap.range S.f.hom) + Module.finrank Λ (LinearMap.range S.g.hom) =
      Module.finrank Λ S.X₂ := by
  have hn := LinearMap.finrank_range_add_finrank_ker S.g.hom
  rw [← hS.moduleCat_range_eq_ker] at hn
  omega

open DerivedCategory in
/-- **Additivity of Euler characteristics along a distinguished triangle.** For a distinguished
triangle `K₁ → K₂ → K₃ → K₁[1]` in the derived category of vector spaces over a field whose
cohomology spaces are finite-dimensional, and finitely many nonzero for `K₁` and `K₃`,
`χ(K₂) = χ(K₁) + χ(K₃)`, where `χ(K) = Σ_n (-1)^n dim H^n(K)`. -/
theorem finsum_negOnePow_finrank_homology_obj₂ [HasDerivedCategory.{v} (ModuleCat.{v} Λ)]
    (T : Triangle (DerivedCategory (ModuleCat.{v} Λ))) (hT : T ∈ distTriang _)
    [h₁ : ∀ n, FiniteDimensional Λ ((homologyFunctor (ModuleCat.{v} Λ) n).obj T.obj₁)]
    [h₂ : ∀ n, FiniteDimensional Λ ((homologyFunctor (ModuleCat.{v} Λ) n).obj T.obj₂)]
    [h₃ : ∀ n, FiniteDimensional Λ ((homologyFunctor (ModuleCat.{v} Λ) n).obj T.obj₃)]
    (s₁ : (Function.support fun n : ℤ ↦
      Module.finrank Λ ((homologyFunctor (ModuleCat.{v} Λ) n).obj T.obj₁)).Finite)
    (s₃ : (Function.support fun n : ℤ ↦
      Module.finrank Λ ((homologyFunctor (ModuleCat.{v} Λ) n).obj T.obj₃)).Finite) :
    ∑ᶠ n : ℤ, (n.negOnePow : ℤ) *
        (Module.finrank Λ ((homologyFunctor (ModuleCat.{v} Λ) n).obj T.obj₂) : ℤ) =
      ∑ᶠ n : ℤ, (n.negOnePow : ℤ) *
          (Module.finrank Λ ((homologyFunctor (ModuleCat.{v} Λ) n).obj T.obj₁) : ℤ) +
        ∑ᶠ n : ℤ, (n.negOnePow : ℤ) *
          (Module.finrank Λ ((homologyFunctor (ModuleCat.{v} Λ) n).obj T.obj₃) : ℤ) := by
  set a : ℤ → ℤ := fun n ↦ Module.finrank Λ ((homologyFunctor (ModuleCat.{v} Λ) n).obj T.obj₁)
  set b : ℤ → ℤ := fun n ↦ Module.finrank Λ ((homologyFunctor (ModuleCat.{v} Λ) n).obj T.obj₂)
  set c : ℤ → ℤ := fun n ↦ Module.finrank Λ ((homologyFunctor (ModuleCat.{v} Λ) n).obj T.obj₃)
  let r : ℤ → ℤ := fun n ↦
    Module.finrank Λ (LinearMap.range ((homologyFunctor (ModuleCat.{v} Λ) n).map T.mor₁).hom)
  let s : ℤ → ℤ := fun n ↦
    Module.finrank Λ (LinearMap.range ((homologyFunctor (ModuleCat.{v} Λ) n).map T.mor₂).hom)
  let t : ℤ → ℤ := fun n ↦
    Module.finrank Λ (LinearMap.range (HomologySequence.δ T n (n + 1) rfl).hom)
  have hb (n : ℤ) : b n = r n + s n := by
    have := finrank_range_add_finrank_range_of_exact (HomologySequence.exact₂ T hT n)
    simp only [b, r, s]
    exact_mod_cast this.symm
  have hc (n : ℤ) : c n = s n + t n := by
    have := finrank_range_add_finrank_range_of_exact (HomologySequence.exact₃ T hT n (n + 1) rfl)
    simp only [c, s, t]
    exact_mod_cast this.symm
  have ha (n : ℤ) : a (n + 1) = t n + r (n + 1) := by
    have := finrank_range_add_finrank_range_of_exact (HomologySequence.exact₁ T hT n (n + 1) rfl)
    simp only [a, t, r]
    exact_mod_cast this.symm
  have ha' (n : ℤ) : a n = t (n - 1) + r n := by
    have := ha (n - 1)
    rwa [sub_add_cancel] at this
  -- finiteness of supports
  have hsa : (Function.support a).Finite := s₁.subset fun n hn ↦ by
    simpa [a] using hn
  have hsc : (Function.support c).Finite := s₃.subset fun n hn ↦ by
    simpa [c] using hn
  have ht0 (n : ℤ) : 0 ≤ t n := Int.natCast_nonneg _
  have hs0 (n : ℤ) : 0 ≤ s n := Int.natCast_nonneg _
  have hr0 (n : ℤ) : 0 ≤ r n := Int.natCast_nonneg _
  have hst : (Function.support t).Finite := hsc.subset fun n hn ↦ by
    simp only [Function.mem_support] at hn ⊢
    have := hc n
    have := hs0 n
    have := ht0 n
    omega
  have hsb : (Function.support b).Finite := (hsa.union hsc).subset fun n hn ↦ by
    simp only [Function.mem_support, Set.mem_union] at hn ⊢
    by_contra h
    push Not at h
    have h1 := hb n; have h2 := hc n; have h3 := ha' n
    have := ht0 (n - 1); have := hs0 n; have := hr0 n; have := ht0 n
    omega
  let u : ℤ → ℤ := fun n ↦ -((n.negOnePow : ℤ) * t n)
  have hsu : (Function.support u).Finite := hst.subset fun n hn ↦ by
    simp only [Function.mem_support, u] at hn ⊢
    intro h; exact hn (by simp [h])
  have key (n : ℤ) : (n.negOnePow : ℤ) * b n - (n.negOnePow : ℤ) * a n -
      (n.negOnePow : ℤ) * c n = u n - u (n - 1) := by
    have hneg : ((n - 1).negOnePow : ℤ) = -(n.negOnePow : ℤ) := by
      rw [Int.negOnePow_sub, Int.negOnePow_one]; push_cast; ring
    simp only [u, hneg, hb n, hc n, ha' n]
    ring
  have hfin (f : ℤ → ℤ) (hf : (Function.support f).Finite) :
      (Function.support fun n ↦ (n.negOnePow : ℤ) * f n).Finite :=
    hf.subset fun n hn ↦ by
      simp only [Function.mem_support] at hn ⊢
      intro h; exact hn (by simp [h])
  have hshift : ∑ᶠ n : ℤ, u (n - 1) = ∑ᶠ n : ℤ, u n :=
    finsum_comp_equiv (Equiv.subRight (1 : ℤ)) (f := u)
  have hsu' : (Function.support fun n : ℤ ↦ u (n - 1)).Finite := by
    have : (Function.support fun n : ℤ ↦ u (n - 1)) =
        (Equiv.subRight (1 : ℤ)) ⁻¹' Function.support u := rfl
    rw [this]
    exact hsu.preimage (Equiv.injective _).injOn
  have htot : ∑ᶠ n : ℤ, ((n.negOnePow : ℤ) * b n - (n.negOnePow : ℤ) * a n -
      (n.negOnePow : ℤ) * c n) = 0 := by
    simp_rw [key]
    rw [finsum_sub_distrib hsu hsu', hshift, sub_self]
  have hB := hfin b hsb
  have hA := hfin a hsa
  have hC := hfin c hsc
  have hBA : (Function.support fun n : ℤ ↦
      (n.negOnePow : ℤ) * b n - (n.negOnePow : ℤ) * a n).Finite :=
    (hB.union hA).subset fun n hn ↦ by
      simp only [Function.mem_support, Set.mem_union] at hn ⊢
      by_contra h
      push Not at h
      exact hn (by rw [h.1, h.2, sub_zero])
  rw [finsum_sub_distrib hBA hC, finsum_sub_distrib hB hA] at htot
  linarith

end Triangle

section Sheaves

attribute [local instance 20000] HasDerivedCategory.ofIsGrothendieckAbelian

variable (Λ : Type (u + 1)) [Field Λ] [Finite Λ] {k : Type u} [Field k] {Y : Scheme.{u}}
  (f : Y ⟶ Spec (.of k)) [HasCompactification f] [LocallyOfFiniteType f]

open DerivedCategory in
/-- **Additivity of `χ_c` with finite coefficients.** For a short exact sequence
`0 → G₁ → G₂ → G₃ → 0` of constructible étale sheaves of `Λ`-modules on `Y`,
`χ_c(Y_k̄, G₂) = χ_c(Y_k̄, G₁) + χ_c(Y_k̄, G₃)`. -/
theorem torsionCompactEulerCharacteristic_add (h : ringChar Λ ≠ ringChar k)
    {S : ShortComplex (Sheaf Y.smallEtaleTopology (ModuleCat.{u + 1} Λ))} (hS : S.ShortExact)
    [Scheme.IsConstructibleSheaf S.X₁] [Scheme.IsConstructibleSheaf S.X₂]
    [Scheme.IsConstructibleSheaf S.X₃] :
    torsionCompactEulerCharacteristic Λ f S.X₂ =
      torsionCompactEulerCharacteristic Λ f S.X₁ + torsionCompactEulerCharacteristic Λ f S.X₃ := by
  have hS' := hS.map_of_exact (Etale.upperStar (ModuleCat.{u + 1} Λ) f.geometricFiberProj)
  let T := (Etale.compactlySupportedGlobalSections (ModuleCat.{u + 1} Λ)
    f.geometricFiberToAlgebraicClosure).mapTriangle.obj hS'.singleTriangle
  have hT : T ∈ distTriang _ :=
    Functor.map_distinguished _ _ hS'.singleTriangle_distinguished
  have h₁ : ∀ n, FiniteDimensional Λ ((homologyFunctor (ModuleCat.{u + 1} Λ) n).obj T.obj₁) :=
    finiteDimensional_torsionCompactCohomology Λ f h S.X₁
  have h₂ : ∀ n, FiniteDimensional Λ ((homologyFunctor (ModuleCat.{u + 1} Λ) n).obj T.obj₂) :=
    finiteDimensional_torsionCompactCohomology Λ f h S.X₂
  have h₃ : ∀ n, FiniteDimensional Λ ((homologyFunctor (ModuleCat.{u + 1} Λ) n).obj T.obj₃) :=
    finiteDimensional_torsionCompactCohomology Λ f h S.X₃
  exact finsum_negOnePow_finrank_homology_obj₂ T hT
    (finite_support_finrank_torsionCompactCohomology Λ f h S.X₁)
    (finite_support_finrank_torsionCompactCohomology Λ f h S.X₃)

end Sheaves

end Langlands.Henniart.Laumon
