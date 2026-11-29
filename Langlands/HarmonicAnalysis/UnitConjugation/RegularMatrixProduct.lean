import Langlands.HarmonicAnalysis.UnitConjugation.DiagonalAdjoint
import Langlands.HarmonicAnalysis.UnitConjugation.MatrixAdjointMultiplicity

/-! # Regular elements in a finite product of split matrix algebras -/

noncomputable section

namespace Langlands.HarmonicAnalysis.UnitConjugation

open Function Matrix Module

universe u v w

/-- The zero multiplicity of the adjoint characteristic polynomial in a finite
product is the sum of the multiplicities in its factors. -/
theorem adjointZeroMultiplicity_pi
    {F : Type u} [Field F] {ι : Type v} [Fintype ι] {A : ι → Type w}
    [∀ i, Ring (A i)] [∀ i, Algebra F (A i)] [∀ i, FiniteDimensional F (A i)]
    (x : ∀ i, A i) :
    (adjointEndomorphism F x).charpoly.natTrailingDegree =
      ∑ i, (adjointEndomorphism F (x i)).charpoly.natTrailingDegree := by
  classical
  let L : End F (∀ i, A i) := adjointEndomorphism F x
  let Li (i : ι) : End F (A i) := adjointEndomorphism F (x i)
  have hpow (n : ℕ) (y : ∀ i, A i) (i : ι) : (L ^ n) y i = (Li i ^ n) (y i) := by
    induction n with
    | zero => rfl
    | succ n ih =>
      simp only [pow_succ', Module.End.mul_apply]
      change Li i ((L ^ n) y i) = Li i ((Li i ^ n) (y i))
      rw [ih]
  have hmem (y : ∀ i, A i) : y ∈ L.maxGenEigenspace 0 ↔
      ∀ i, y i ∈ (Li i).maxGenEigenspace 0 := by
    simp only [Module.End.mem_maxGenEigenspace, zero_smul, sub_zero]
    constructor
    · rintro ⟨n, hn⟩ i
      exact ⟨n, (hpow n y i).symm.trans (congrFun hn i)⟩
    · intro h
      choose n hn using h
      refine ⟨Finset.univ.sup n, funext fun i => ?_⟩
      rw [hpow]
      have hi : n i ≤ Finset.univ.sup n := Finset.le_sup (Finset.mem_univ i)
      obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hi
      rw [hk, add_comm, pow_add, Module.End.mul_apply, hn, map_zero]
      rfl
  let e : L.maxGenEigenspace 0 ≃ₗ[F] ∀ i, (Li i).maxGenEigenspace 0 :=
    { toFun := fun y i => ⟨y.val i, (hmem y.val).mp y.property i⟩
      invFun := fun y => ⟨fun i => (y i).val, (hmem _).mpr fun i => (y i).property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  simp_rw [← LinearMap.finrank_maxGenEigenspace_zero_eq]
  exact e.finrank_eq.trans (Module.finrank_pi_fintype _)

/-- In a split presentation of a finite-dimensional algebra, regular elements
admit a choice of diagonal coordinates with distinct entries in each factor. -/
def RegularMatrixProductStatement : Prop :=
  ∀ (F : Type u) [Field F] [IsAlgClosed F] (A : Type v) [Ring A] [Algebra F A]
    [FiniteDimensional F A] (ι : Type w) [Fintype ι] (d : ι → ℕ)
    (_e : A ≃ₐ[F] ∀ i, Matrix (Fin (d i)) (Fin (d i)) F),
    lieAlgebraRank F A = ∑ i, d i ∧
      ∀ x : A, x ∈ regularSet F A →
        ∃ (a : ∀ i, Fin (d i) → F) (e' : A ≃ₐ[F] ∀ i, Matrix (Fin (d i)) (Fin (d i)) F),
          (∀ i, Injective (a i)) ∧ e' x = fun i => diagonal (a i)

theorem regularMatrixProduct : RegularMatrixProductStatement.{u, v, w} := by
  classical
  intro F _ _ A _ _ _ ι _ d e
  let m (x : A) (i : ι) := (adjointEndomorphism F (e x i)).charpoly.natTrailingDegree
  have hsum (x : A) : (adjointEndomorphism F x).charpoly.natTrailingDegree = ∑ i, m x i := by
    rw [← charpoly_adjointEndomorphism_algEquiv e]
    exact adjointZeroMultiplicity_pi (e x)
  have hle (x : A) (i : ι) : d i ≤ m x i := by
    simpa only [Fintype.card_fin] using
      (matrixAdjointMultiplicity F (Fin (d i)) (e x i)).1
  obtain ⟨x₀, hx₀⟩ := regularSet_nonempty F (A := A)
  have hlower : ∑ i, d i ≤ lieAlgebraRank F A := by
    rw [← (mem_regularSet_iff F x₀).mp hx₀, hsum]
    exact Finset.sum_le_sum fun i _ => hle x₀ i
  let a₀ (i : ι) : Fin (d i) → F := Infinite.natEmbedding F ∘ Fin.val
  let y := e.symm (fun i => diagonal (a₀ i))
  have heq (i : ι) : m y i = d i := by
    change (adjointEndomorphism F (e y i)).charpoly.natTrailingDegree = d i
    rw [show e y = (fun i => diagonal (a₀ i)) from e.apply_symm_apply _]
    simpa only [Fintype.card_fin] using
      (diagonalAdjoint F (Fin (d i)) (a₀ i) ((Infinite.natEmbedding F).injective.comp
        Fin.val_injective)).1
  have hrank : lieAlgebraRank F A = ∑ i, d i := by
    apply le_antisymm _ hlower
    simpa only [hsum, heq] using lieAlgebraRank_le F y
  refine ⟨hrank, fun x hx => ?_⟩
  have hmin (i : ι) : m x i ≤ d i := by
    by_contra! hi
    have hlt := Finset.sum_lt_sum (fun j (_ : j ∈ Finset.univ) => hle x j)
      ⟨i, Finset.mem_univ i, hi⟩
    have hx' := (mem_regularSet_iff F x).mp hx
    rw [hsum, hrank] at hx'
    exact (lt_irrefl _ : ¬ (∑ i, d i) < ∑ i, d i) (hx' ▸ hlt)
  have hdiag (i : ι) := (matrixAdjointMultiplicity F (Fin (d i)) (e x i)).2
    (by simpa only [Fintype.card_fin] using hmin i)
  choose a E ha hE using hdiag
  exact ⟨a, e.trans (AlgEquiv.piCongrRight E), ha, funext hE⟩

end Langlands.HarmonicAnalysis.UnitConjugation
