import Langlands.Algebra.DivisionFieldEmbeddingsProof
import Langlands.BaseChange.RegularNormCentralizerAlgebra
import Langlands.JacquetLanglands.DivisionMatching
import Langlands.JacquetLanglands.DivisionMatchingAdjointDefect

/-! # The common field of corresponding regular centralizers -/

noncomputable section

namespace Langlands.JacquetLanglands

open BaseChange CentralSimple _root_.Polynomial
open scoped TensorProduct

universe u

section Commutant

variable {F K A : Type u} [Field F] [Field K] [Algebra F K]
  [Ring A] [Algebra F A]

/-- When a field embedded in an algebra has the dimension of the commutant
of a unit it contains, its image is the entire commutant. -/
theorem range_eq_ker_unitAdjointDefect_of_finrank [Nontrivial A] [FiniteDimensional F A]
    (j : K →ₐ[F] A) (g : Aˣ) (t : K) (ht : j t = g.val)
    (hdim : Module.finrank F K = Module.finrank F (unitAdjointDefect (F := F) g).ker) :
    j.toLinearMap.range = (unitAdjointDefect (F := F) g).ker := by
  refine Submodule.eq_of_le_of_finrank_le ?_ ?_
  · rintro _ ⟨a, rfl⟩
    apply (mem_ker_unitAdjointDefect g _).2
    rw [← ht]
    exact (Commute.all a t).map j
  · rw [LinearMap.finrank_range_of_inj j.injective, hdim]

end Commutant

section Polynomial

variable {F D : Type u} [Field F] [DivisionRing D] [Algebra F D] [FiniteDimensional F D]
  [Algebra.IsCentral F D] {n : ℕ}

private abbrev Mat := Matrix (Fin n) (Fin n) F

private theorem reducedCharpoly_map_chart_of_degree {L : Type u} [Field L] [Algebra F L]
    (hn : n = reducedDegree F D) (e : L ⊗[F] D ≃ₐ[L] Matrix (Fin n) (Fin n) L) (a : D) :
    (reducedCharpoly F D a).map (algebraMap F L) = (e (1 ⊗ₜ[F] a)).charpoly := by
  subst n
  exact reducedCharpoly_map_chart F D e a

private def divisionRootEvaluation (P : F[X]) (a : D) (h : aeval a P = 0) :
    AdjoinRoot P →ₐ[F] D :=
  Ideal.Quotient.liftₐ _ (aeval a) fun _ hf => by
    obtain ⟨q, rfl⟩ := Ideal.mem_span_singleton.mp hf
    rw [map_mul, h, zero_mul]

omit [FiniteDimensional F D] [Algebra.IsCentral F D] in
@[simp] private theorem divisionRootEvaluation_root (P : F[X]) (a : D) (h : aeval a P = 0) :
    divisionRootEvaluation P a h (AdjoinRoot.root P) = a :=
  aeval_X a

/-- Field embeddings evaluating a common root at corresponding elements have
matching characteristic polynomials at every field element. -/
theorem charpoly_eq_reducedCharpoly_of_root_embeddings
    {g : GeneralLinear n F} {z : Dˣ} (hz : Corresponds F D g z)
    {P : F[X]} (j : AdjoinRoot P →ₐ[F] Mat (F := F) (n := n))
    (j' : AdjoinRoot P →ₐ[F] D)
    (hj : j (AdjoinRoot.root P) = g.val) (hj' : j' (AdjoinRoot.root P) = z.val)
    (a : AdjoinRoot P) :
    (j a).charpoly = reducedCharpoly F D (j' a) := by
  let L := finiteGaloisSplittingField F D
  obtain ⟨e, he⟩ := exists_corresponding_matrix_chart hz
  let ι : D →ₐ[F] L ⊗[F] D := Algebra.TensorProduct.includeRight
  let J := (AlgHom.mapMatrix (Algebra.ofId F L)).comp j
  let J' := ((e.restrictScalars F).toAlgHom.comp ι).comp j'
  have hJ : J = J' := by
    apply AdjoinRoot.algHom_ext
    change (j (AdjoinRoot.root P)).map (algebraMap F L) =
      e (1 ⊗ₜ[F] j' (AdjoinRoot.root P))
    rw [hj, hj', he]
  apply Polynomial.map_injective (algebraMap F L) (algebraMap F L).injective
  rw [← Matrix.charpoly_map, reducedCharpoly_map_chart_of_degree hz.eq_reducedDegree e]
  exact congrArg Matrix.charpoly (DFunLike.congr_fun hJ a)

/-- A corresponding regular pair is obtained by evaluating the root of one field
polynomial in the two algebras. Both embeddings have image the respective commutant. -/
theorem exists_matched_field_embeddings {g : GeneralLinear n F} {z : Dˣ}
    (hz : Corresponds F D g z) :
    let P := g.val.charpoly
    ∃ (j : AdjoinRoot P →ₐ[F] Mat (F := F) (n := n)) (j' : AdjoinRoot P →ₐ[F] D),
      j (AdjoinRoot.root P) = g.val ∧ j' (AdjoinRoot.root P) = z.val ∧
      j.toLinearMap.range = (unitAdjointDefect (F := F) g).ker ∧
      j'.toLinearMap.range = (unitAdjointDefect (F := F) z).ker := by
  let P := g.val.charpoly
  have : Fact (Irreducible P) := ⟨hz.1.2⟩
  have : NeZero n := ⟨by rw [hz.eq_reducedDegree]; exact (reducedDegree_pos F D).ne'⟩
  let j := charpolyRootEvaluation g.val
  have heval : aeval z.val P = 0 := by
    change aeval z.val g.val.charpoly = 0
    rw [hz.2.2]
    exact CentralDivision.aeval_reducedCharpoly F D z.val
  let j' := divisionRootEvaluation P z.val heval
  have hj : j (AdjoinRoot.root P) = g.val := charpolyRootEvaluation_root _
  have hj' : j' (AdjoinRoot.root P) = z.val := divisionRootEvaluation_root _ _ _
  have hp : Module.finrank F (AdjoinRoot P) = n := by
    rw [(AdjoinRoot.powerBasis g.val.charpoly_monic.ne_zero).finrank]
    change g.val.charpoly.natDegree = n
    simp
  have hk : Module.finrank F (unitAdjointDefect (F := F) g).ker = n :=
    finrank_ker_adjointDefect g hz.1.1
  have hk' := (division_adjointDefect_of_corresponds hz).2.1
  exact ⟨j, j', hj, hj',
    range_eq_ker_unitAdjointDefect_of_finrank j g _ hj (hp.trans hk.symm),
    range_eq_ker_unitAdjointDefect_of_finrank j' z _ hj' (hp.trans hk'.symm)⟩

end Polynomial

end Langlands.JacquetLanglands
