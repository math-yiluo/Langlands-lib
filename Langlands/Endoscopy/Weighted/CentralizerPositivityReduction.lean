import Langlands.Endoscopy.Weighted.CentralizerPositivity
import Langlands.Endoscopy.Weighted.LeviTorusUnipotent

/-! # Reductions for the positivity of the Iwasawa heights

Two reductions used in the proof of Arthur's positivity lemma for the actual heights of the
centralizer descent.

* For height data `D : TwistedHeightData B U M R a`, the family `{-H_S(g)}` is a positive
  orthogonal set as soon as `-H_S(n)` is a nonnegative multiple of `v` for every `n ∈ N(S')`,
  whenever `S` and `S'` are adjacent along `v` (Arthur 1976, proof of Lemma 3.6, first step).
* For a root realization whose reflections are realized by the normalizer of the torus, the
  reflection in a realized root `α` acts on cocharacter vectors as
  `ν ↦ ν - ⟨χ_α, ν⟩ · (2 / ⟪α, α⟫) α`, and the coroot vector `(2 / ⟪α, α⟫) α` is a rational
  multiple of a cocharacter vector. -/

noncomputable section
open CategoryTheory AlgebraicGeometry TensorProduct
open scoped CategoryTheory.MonObj RealInnerProductSpace

namespace Langlands.Endoscopy.Weighted

open GroupScheme GMFamily Langlands.AlgebraicGeometry.PointTopology

universe u v w

section Reduction

attribute [local instance] twistedHeightTopology

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {G M : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left] [IsAffine M.X.left]
  {X : Type v} {E : Type w} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {B : TwistedSpace (rationalPoints G) X} {U : TwistedUnit B}
  {R : Finset E} {a : Submodule ℝ E}

namespace TwistedHeightData

variable (D : TwistedHeightData B U M R a)

/-- The height of a point of `N(S)` at the chamber `S` vanishes. -/
theorem height_of_mem {S : Finset E} (hS : S ∈ parabolics R a) {n : rationalPoints G}
    (hn : n ∈ D.N S) : D.height n S = 0 := by
  have h := D.height_eq hS hn 1 U.K.one_mem
  rw [map_one, mul_one, mul_one] at h
  rw [h]
  simpa using D.leviHeight_mul 1 1

/-- **The first step of Arthur's argument.** For chambers `S`, `S'` and `g = u' m' k` along
`S'`, `-H_S(g) + H_{S'}(g) = -H_S(n')` with `n' = m'⁻¹ u' m' ∈ N(S')`. -/
theorem exists_neg_height_sub {S S' : Finset E} (hS : S ∈ parabolics R a)
    (hS' : S' ∈ parabolics R a) (g : rationalPoints G) :
    ∃ n ∈ D.N S', (-D.height g) S - (-D.height g) S' = -D.height n S := by
  obtain ⟨m, u, hu, k, hk, rfl⟩ := D.factor S' hS' g
  refine ⟨(D.embedM m)⁻¹ * u * D.embedM m, ?_, ?_⟩
  · simpa [map_inv, inv_inv] using D.normalizes S' hS' m⁻¹ u hu
  · have he : u * D.embedM m * k =
        D.embedM m * ((D.embedM m)⁻¹ * u * D.embedM m) * k := by group
    rw [Pi.neg_apply, Pi.neg_apply, D.height_eq hS' hu m hk, he, D.height_mul hS m _ hk]
    abel

/-- **Reduction of positivity to the chamber subgroups.** If, for all chambers `S`, `S'`
adjacent along `v`, the negative height `-H_S(n)` of every `n ∈ N(S')` is a nonnegative multiple
of `v`, then the negative heights `{-H_S(g)}` of every `g` form a positive orthogonal set. -/
theorem isPositiveOrthogonalSet_neg_height
    (hcore : ∀ S ∈ parabolics R a, ∀ S' ∈ parabolics R a, ∀ v : a,
      IsAdjacentAlong R a S S' v → ∀ n ∈ D.N S', ∃ r : ℝ, 0 ≤ r ∧ -D.height n S = r • v)
    (g : rationalPoints G) : IsPositiveOrthogonalSet R a (-D.height g) := by
  intro S hS S' hS' v hv
  obtain ⟨n, hn, he⟩ := D.exists_neg_height_sub hS hS' g
  rw [he]
  exact hcore S hS S' hS' v hv n hn

end TwistedHeightData

end Reduction

section Reflection

variable {F : Type u} [Field F] {E : Type w} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
  {A₀ : CommGroupScheme (Spec (CommRingCat.of F))} {i : A₀.toGrp ⟶ G} {R : Finset E}

namespace RootRealization

variable (Rr : RootRealization i R)

theorem vector_zero : Rr.vector 0 = 0 := Rr.cocharacterVectorHom.map_zero

theorem vector_neg (ν : cocharacterLattice A₀) : Rr.vector (-ν) = -Rr.vector ν :=
  Rr.cocharacterVectorHom.map_neg ν

theorem vector_sub (ν ν' : cocharacterLattice A₀) :
    Rr.vector (ν - ν') = Rr.vector ν - Rr.vector ν' := Rr.cocharacterVectorHom.map_sub ν ν'

theorem vector_mem_space (ν : cocharacterLattice A₀) : Rr.vector ν ∈ Rr.space :=
  (Rr.equiv (1 ⊗ₜ ν)).2

/-- A vector of the realized space orthogonal to every cocharacter vector vanishes. -/
theorem eq_zero_of_inner_vector {x : E} (hx : x ∈ Rr.space)
    (h : ∀ ν : cocharacterLattice A₀, ⟪x, Rr.vector ν⟫ = 0) : x = 0 := by
  have key : ∀ y : ℝ ⊗[ℤ] cocharacterLattice A₀, ⟪x, (Rr.equiv y : E)⟫ = 0 := by
    intro y
    induction y using TensorProduct.inductionOn with
    | tmul r ν =>
      have hr : r ⊗ₜ[ℤ] ν = r • ((1 : ℝ) ⊗ₜ[ℤ] ν) := by
        rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
      rw [hr, map_smul, Submodule.coe_smul, inner_smul_right,
        show ⟪x, (Rr.equiv ((1 : ℝ) ⊗ₜ[ℤ] ν) : E)⟫ = 0 from h ν, mul_zero]
    | add y y' hy hy' => rw [map_add, Submodule.coe_add, inner_add_right, hy, hy', add_zero]
  have hxx : ⟪x, x⟫ = 0 := by
    have := key (Rr.equiv.symm ⟨x, hx⟩)
    simpa using this
  exact inner_self_eq_zero.1 hxx

/-- A root of `R` in the realized space is represented by a relative root of the torus. -/
theorem exists_relativeRoot {α : E} (hα : α ∈ R) (hs : α ∈ Rr.space) :
    ∃ χ ∈ relativeRoots i, ∀ ν : cocharacterLattice A₀,
      ⟪α, Rr.vector ν⟫ = (latticePairing A₀ χ ν : ℝ) := by
  rcases (Rr.roots α).1 hα with hp | ⟨-, χ, hχ, h⟩
  · exfalso
    have h0 : α ∈ Rr.spaceᗮ := Rr.padSpan ▸ Submodule.subset_span hp
    have hz : α = 0 := inner_self_eq_zero.1 (Submodule.inner_right_of_mem_orthogonal hs h0)
    exact Rr.padRoots.1 (hz ▸ hp)
  · exact ⟨χ, hχ, h⟩

/-- **The realized reflection in a root.** For a root `α` of `R` in the realized space, a
rational point `n` of the normalizer acts on cocharacter vectors as
`ν ↦ ν - ⟨χ, ν⟩ · (2 / ⟪α, α⟫) α`, where `χ` is the relative root represented by `α`. In
particular `n` fixes the vector of every cocharacter orthogonal to `α`. -/
theorem exists_reflection (hR : Rr.RealizesReflections) {α : E} (hα : α ∈ R)
    (hs : α ∈ Rr.space) :
    ∃ n : normalizerPoints i, ∃ χ ∈ relativeRoots i,
      (∀ ν : cocharacterLattice A₀, ⟪α, Rr.vector ν⟫ = (latticePairing A₀ χ ν : ℝ)) ∧
      ∀ ν : cocharacterLattice A₀, Rr.vector (ν ≫ (normalizingAut i n).hom) =
        Rr.vector ν - (latticePairing A₀ χ ν : ℝ) • ((2 / ⟪α, α⟫) • α) := by
  obtain ⟨n, hn⟩ := hR α hα hs
  obtain ⟨χ, hχ, hpair⟩ := Rr.exists_relativeRoot hα hs
  refine ⟨n, χ, hχ, hpair, fun ν => ?_⟩
  rw [hn ν, real_inner_comm, hpair ν, smul_smul, mul_div_assoc', mul_comm _ (2 : ℝ)]

/-- **The coroot vector is a rational multiple of a cocharacter vector.** For a nonzero root
`α` of `R` in the realized space, `k · (2 / ⟪α, α⟫) α` is the vector of a cocharacter for some
nonzero integer `k`. -/
theorem exists_coroot_eq_vector (hR : Rr.RealizesReflections) {α : E} (hα : α ∈ R)
    (hs : α ∈ Rr.space) (hα0 : α ≠ 0) :
    ∃ (ν : cocharacterLattice A₀) (k : ℤ), k ≠ 0 ∧
      (k : ℝ) • ((2 / ⟪α, α⟫) • α) = Rr.vector ν := by
  obtain ⟨n, χ, -, hpair, hn⟩ := Rr.exists_reflection hR hα hs
  obtain ⟨ν, hν⟩ : ∃ ν : cocharacterLattice A₀, ⟪α, Rr.vector ν⟫ ≠ 0 := by
    by_contra h
    exact hα0 (Rr.eq_zero_of_inner_vector hs fun ν => not_not.1 fun h' => h ⟨ν, h'⟩)
  refine ⟨ν - ν ≫ (normalizingAut i n).hom, latticePairing A₀ χ ν, ?_, ?_⟩
  · intro h0
    apply hν
    rw [hpair ν, h0, Int.cast_zero]
  · rw [Rr.vector_sub, hn ν]
    abel

end RootRealization

end Reflection


end Langlands.Endoscopy.Weighted
