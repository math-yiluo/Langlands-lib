import Langlands.Endoscopy.Rigid.Global.Characters
import Langlands.Endoscopy.Rigid.Global.ShapiroSection
import Langlands.Global.Arithmetic.KrasnerNeighborhood
import Langlands.GaloisCohomology.Global.BrauerSequence.RealComparison
import Mathlib.Analysis.Normed.Unbundled.SpectralNorm

/-! # The decomposition embeddings for the global rigid band

Kaletha, *Global rigid inner forms*, §3.5, uses the local absolute Galois
groups as closed subgroups for Shapiro induction at every place.
-/

noncomputable section

namespace Langlands.Endoscopy.Rigid.Global

open NumberField IsDedekindDomain Galois Polynomial IntermediateField
open Langlands.Global.FieldRealization Langlands.GaloisCohomology

universe u

variable {F : Type u} [Field F]

private theorem mem_image_of_root {L : Type*} [Field L] [Algebra F L]
    (j : AlgebraicClosure F →ₐ[F] L) {g : F[X]} (hg : g ≠ 0) {z : L} (hz : aeval z g = 0) :
    ∃ x, j x = z := by
  apply (IsAlgClosed.splits (g.map (algebraMap F (AlgebraicClosure F)))).mem_range_of_isRoot
    (map_ne_zero hg) (i := j.toRingHom)
  have he : j.toRingHom.comp (algebraMap F (AlgebraicClosure F)) = algebraMap F L :=
    RingHom.ext fun x => j.commutes x
  rw [Polynomial.map_map, he, IsRoot.def, eval_map_algebraMap]
  exact hz

private theorem finite_fixed {K : Type*} [NontriviallyNormedField K] [CompleteSpace K]
    [IsUltrametricDist K] [CharZero K] [Algebra F K] (hd : DenseRange (algebraMap F K))
    (j : AlgebraicClosure F →ₐ[F] AlgebraicClosure K)
    (σ : Gal(AlgebraicClosure K/K)) (h : ∀ x, σ (j x) = j x) : σ = 1 := by
  let : NormedField (AlgebraicClosure K) := spectralNorm.normedField K _
  let : NormedAlgebra K (AlgebraicClosure K) := spectralNorm.normedAlgebra K _
  apply AlgEquiv.ext
  intro x
  have hx : IsSeparable K x := Algebra.IsSeparable.isSeparable _ _
  obtain ⟨g, hg, hdeg, hc⟩ := exists_monic_and_natDegree_eq_and_norm_map_algebraMap_coeff_sub_lt
    hd (minpoly.monic hx.isIntegral) (coefficientRadius_pos (K := K) x)
  obtain ⟨z, hz, he⟩ := exists_root_adjoin_eq_of_coeff_lt x hx (IsAlgClosed.splits _)
    (g.map (algebraMap F K)) (hg.map _) (by rw [natDegree_map, hdeg]) hc (IsAlgClosed.splits _)
  have hz' : aeval z g = 0 := by
    simpa only [aeval_def, eval₂_map, ← IsScalarTower.algebraMap_eq] using hz
  obtain ⟨a, rfl⟩ := mem_image_of_root j hg.ne_zero hz'
  have hmem : x ∈ K⟮j a⟯ := he ▸ mem_adjoin_simple_self K x
  clear hx hdeg hc he
  change σ x = x
  induction hmem using IntermediateField.adjoin_induction with
  | mem y hy => obtain rfl := Set.mem_singleton_iff.mp hy; exact h a
  | algebraMap b => exact σ.commutes b
  | add a b _ _ ha hb => rw [map_add, ha, hb]
  | inv a _ ha => rw [map_inv₀, ha]
  | mul a b _ _ ha hb => rw [map_mul, ha, hb]

variable [NumberField F]

private theorem infinite_fixed (w : InfinitePlace F)
    (j : AlgebraicClosure F →ₐ[F] AlgebraicClosure w.Completion)
    (σ : Gal(AlgebraicClosure w.Completion/w.Completion)) (h : ∀ x, σ (j x) = j x) : σ = 1 := by
  rcases closureToComplex_comp_eq w σ with e | ⟨_, e⟩
  · exact AlgEquiv.ext fun x => (closureToComplex w).injective (e x)
  obtain ⟨z, hz⟩ := closureToComplex_surjective w Complex.I
  have hz' : aeval z (X ^ 2 + 1 : F[X]) = 0 := by
    apply (closureToComplex w).injective
    rw [map_add, map_pow, aeval_X, map_one, map_add, map_pow, hz, map_one, Complex.I_sq,
      neg_add_cancel, map_zero]
  have hne : (X ^ 2 + 1 : F[X]) ≠ 0 := by
    intro e0
    simpa using congrArg (Polynomial.eval (0 : F)) e0
  obtain ⟨a, rfl⟩ := mem_image_of_root j hne hz'
  have hI := e (j a)
  rw [h, hz] at hI
  exact absurd (congrArg Complex.im hI) (by norm_num)

/-- The absolute decomposition homomorphism is injective at every place. -/
theorem decomp_injective (ι : PlaceEmbeddings F (AlgebraicClosure F)) (v : Place F) :
    Function.Injective (decomp ι v) := by
  apply (injective_iff_map_eq_one (decomp ι v)).mpr
  intro σ hσ
  have h (x) : σ (embedding ι v x) = embedding ι v x := by
    rw [← decompositionHom_apply (embedding ι v) σ x]
    change embedding ι v (decomp ι v σ x) = _
    rw [hσ]
    rfl
  cases v with
  | inl w => exact infinite_fixed w (ι.infinite w) σ h
  | inr p =>
    let _ : NontriviallyNormedField (p.adicCompletion F) :=
      Valued.toNontriviallyNormedField (p.adicCompletion F) (WithZero (Multiplicative ℤ))
    open scoped Valued in
      exact finite_fixed (p.denseRange_algebraMap F) (ι.finite p) σ h

/-- A continuous normalized retraction for Shapiro induction at the chosen lift of `v`. -/
def decompositionSection (ι : PlaceEmbeddings F (AlgebraicClosure F)) (v : Place F) :
    ShapiroSection (decomp ι v) := ShapiroSection.ofInjective (decomp_injective ι v)

end Langlands.Endoscopy.Rigid.Global
