import Langlands.Endoscopy.Weighted.BoundedGrid
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra
import Mathlib.RingTheory.Jacobson.Ring

/-! # Testing grid avoidance on transcendence bases -/

noncomputable section

namespace Langlands.Endoscopy.Weighted.GridSpecialization

open MvPolynomial
open scoped IntermediateField.algebraAdjoinAdjoin

universe u v w a b c

variable {ι : Type v} {ξ : Type w} {σ : Type a} {K : Type*} [Field K]
  {g : σ → MvPolynomial (ξ ⊕ ι) K} {f : MvPolynomial (ξ ⊕ ι) K}

/-- The equations have no counterexample to avoidance when the parameters
form a transcendence basis of the ambient field. -/
def BasisAvoids (g : σ → MvPolynomial (ξ ⊕ ι) K) (f : MvPolynomial (ξ ⊕ ι) K) : Prop :=
  ∀ (Ω : Type c) [Field Ω] [Algebra K Ω] (Y : ι → Ω),
    IsTranscendenceBasis K Y → Avoids g f Y

private theorem eval_natural {R S : Type*} [CommRing R] [CommRing S] [Algebra K R]
    [Algebra K S] (φ : R →ₐ[K] S) (z : ξ → R) (Y : ι → R) (p : MvPolynomial (ξ ⊕ ι) K) :
    φ (aeval (Sum.elim z Y) p) = aeval (Sum.elim (φ ∘ z) (φ ∘ Y)) p := by
  have he : φ.comp (aeval (Sum.elim z Y)) = aeval (Sum.elim (φ ∘ z) (φ ∘ Y)) := by
    apply MvPolynomial.algHom_ext
    rintro (i | i) <;> simp
  exact DFunLike.congr_fun he p

private theorem avoids_extension [Finite ξ] (h : BasisAvoids.{v,w,a,c,_} g f)
    {F Ω : Type c} [Field F] [Field Ω] [Algebra K F] [Algebra K Ω] [Algebra F Ω]
    [IsScalarTower K F Ω] {Y : ι → F} (hY : IsTranscendenceBasis K Y) :
    Avoids g f (algebraMap F Ω ∘ Y) := by
  intro z hz
  by_contra hn
  let d := aeval (Sum.elim z (algebraMap F Ω ∘ Y)) f
  let S := Algebra.adjoin F (insert d⁻¹ (Set.range z))
  have hS : Algebra.FiniteType F S := (Subalgebra.fg_iff_finiteType S).mp
    (Subalgebra.fg_def.mpr ⟨_, (Set.finite_range z).insert d⁻¹, rfl⟩)
  let z' : ξ → S := fun i => ⟨z i, Algebra.subset_adjoin (.inr (Set.mem_range_self _))⟩
  let Y' := algebraMap F S ∘ Y
  let j := S.val.restrictScalars K
  have he (p : MvPolynomial (ξ ⊕ ι) K) :
      j (aeval (Sum.elim z' Y') p) = aeval (Sum.elim z (algebraMap F Ω ∘ Y)) p :=
    eval_natural j z' Y' p
  have hu : IsUnit (aeval (Sum.elim z' Y') f) := by
    refine IsUnit.of_mul_eq_one (⟨d⁻¹, Algebra.subset_adjoin (.inl rfl)⟩ : S) ?_
    apply Subtype.ext
    change j (_ * _) = j 1
    rw [map_mul, map_one, he]
    exact mul_inv_cancel₀ hn
  obtain ⟨m, hm⟩ := Ideal.exists_maximal S
  let L := S ⧸ m
  let : Field L := Ideal.Quotient.field m
  have : Module.Finite F L := finite_of_finite_type_of_isJacobsonRing F L
  let π := Ideal.Quotient.mkₐ K m
  have hb : IsTranscendenceBasis K (π ∘ Y') := by
    rw [show π ∘ Y' = algebraMap F L ∘ Y by
      funext i
      exact (IsScalarTower.algebraMap_apply F S L (Y i)).symm]
    exact hY.algebraMap_comp
  apply (hu.map π).ne_zero
  rw [eval_natural]
  apply h L _ hb
  intro i
  rw [← eval_natural]
  suffices aeval (Sum.elim z' Y') (g i) = 0 by rw [this, map_zero]
  apply Subtype.ext
  change j _ = j 0
  rw [he, hz, map_zero]

theorem BasisAvoids.independent [Finite ξ] (h : BasisAvoids.{v,w,a,c,_} g f)
    {Ω : Type c} [Field Ω] [Algebra K Ω] {Y : ι → Ω} (hY : AlgebraicIndependent K Y) :
    Avoids g f Y := by
  let A := Algebra.adjoin K (Set.range Y)
  let F := IntermediateField.adjoin K (Set.range Y)
  let x := hY.aevalEquiv ∘ X
  have hx : IsTranscendenceBasis K x :=
    hY.aevalEquiv.isTranscendenceBasis (IsTranscendenceBasis.mvPolynomial ι K)
  have hb : IsTranscendenceBasis K (algebraMap A F ∘ x) := hx.algebraMap_comp
  have he : algebraMap F Ω ∘ (algebraMap A F ∘ x) = Y := by
    funext i
    change algebraMap A Ω (hY.aevalEquiv (X i)) = Y i
    rw [hY.algebraMap_aevalEquiv, aeval_X]
  exact he ▸ avoids_extension (Ω := Ω) h hb

theorem bounded_basis (ι : Type v) (ξ : Type w) (σ : Type a) [Finite ι] [Finite ξ] [Finite σ]
    (d : ℕ) :
    ∃ q : ℕ, ∀ {K : Type u} [Field K] [Countable K] (T : Finset K), q < T.card →
      ∀ (g : σ → MvPolynomial (ξ ⊕ ι) K) (f : MvPolynomial (ξ ⊕ ι) K),
      (∀ i, (g i).totalDegree ≤ d) → f.totalDegree ≤ d →
      BasisAvoids.{v,w,a,max a v w,u} g f →
      ∃ y : ι → K, (∀ i, y i ∈ T) ∧ ∀ (Ω : Type b) [Field Ω] [Algebra K Ω],
        Avoids g f (algebraMap K Ω ∘ y) := by
  obtain ⟨q, hq⟩ := bounded.{u,v,w,a,b} ι ξ σ d
  refine ⟨q, ?_⟩
  intro K _ _ T hT g f hg hf h
  exact hq T hT g f hg hf fun _ _ _ _ hi => h.independent hi

end Langlands.Endoscopy.Weighted.GridSpecialization
