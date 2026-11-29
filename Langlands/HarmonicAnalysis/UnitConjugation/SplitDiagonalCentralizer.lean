import Langlands.HarmonicAnalysis.UnitConjugation.DiagonalAdjoint
import Langlands.HarmonicAnalysis.UnitConjugation.CentralizerScalarExtension

/-! # Centralizers of distinct-entry diagonals in a split product -/

noncomputable section

namespace Langlands.HarmonicAnalysis.UnitConjugation

open Function Matrix Module Polynomial

universe u v w

section CentralPowers

variable {F : Type u} [Field F] {A : Type v} [Ring A] [Algebra F A]

/-- The central multiples of powers of an element. -/
def centralPowers (F : Type u) [Field F] {A : Type v} [Ring A] [Algebra F A] (x : A) : Set A :=
  {y | ∃ z ∈ Subalgebra.center F A, ∃ n : ℕ, y = z * x ^ n}

/-- Every central multiple of a power belongs to the centralizer. -/
theorem centralPowers_subset_centralizer (x : A) :
    centralPowers F x ⊆ Subalgebra.centralizer F ({x} : Set A) := by
  rintro _ ⟨z, hz, n, rfl⟩
  apply (IdempotentCentralizer.mem_centralizer_singleton_iff F).2
  exact ((show Commute x z from Subalgebra.mem_center_iff.mp hz x).mul_right
    ((Commute.refl x).pow_right n)).eq

end CentralPowers

private theorem isCompl_range_ker_of_disjoint {F : Type u} [Field F] {V : Type v}
    [AddCommGroup V] [Module F V] [FiniteDimensional F V] (L : End F V)
    (h : Disjoint L.range L.ker) : IsCompl L.range L.ker := by
  refine ⟨h, codisjoint_iff.mpr ?_⟩
  apply Submodule.eq_top_of_finrank_eq
  have hdim := Submodule.finrank_sup_add_finrank_inf_eq L.range L.ker
  rw [h.eq_bot, finrank_bot, add_zero, L.finrank_range_add_finrank_ker] at hdim
  exact hdim

/-- In a product of full matrix algebras, the centralizer of a tuple of
pairwise-distinct diagonals is a product of diagonal algebras. It complements
the commutator image and is spanned by central multiples of powers of the tuple. -/
def SplitDiagonalCentralizerStatement : Prop :=
  ∀ (F : Type u) [Field F] (ι : Type v) [Fintype ι] (d : ι → ℕ)
    (a : ∀ i, Fin (d i) → F), (∀ i, Injective (a i)) →
    let A := ∀ i, Matrix (Fin (d i)) (Fin (d i)) F
    let x : A := fun i => diagonal (a i)
    let C := Subalgebra.centralizer F ({x} : Set A)
    IsCompl (adjointEndomorphism F x).range C.toSubmodule ∧
      Submodule.span F (centralPowers F x) = C.toSubmodule ∧
      Nonempty (C ≃ₐ[F] ∀ i, Fin (d i) → F)

theorem splitDiagonalCentralizer : SplitDiagonalCentralizerStatement.{u, v} := by
  classical
  intro F _ ι _ d a ha
  let M (i : ι) := Matrix (Fin (d i)) (Fin (d i)) F
  let A := ∀ i, M i
  let x : A := fun i => diagonal (a i)
  let C := Subalgebra.centralizer F ({x} : Set A)
  let L := adjointEndomorphism F x
  have hCi (y : A) (hy : y ∈ C) (i : ι) :
      y i ∈ Subalgebra.centralizer F ({x i} : Set (M i)) := by
    apply (IdempotentCentralizer.mem_centralizer_singleton_iff F).2
    exact congrFun ((IdempotentCentralizer.mem_centralizer_singleton_iff F).mp hy) i
  have hCompl : IsCompl L.range C.toSubmodule := by
    rw [centralizer_singleton_toSubmodule_eq_ker]
    apply isCompl_range_ker_of_disjoint
    rw [Submodule.disjoint_def]
    rintro y ⟨z, rfl⟩ hz
    funext i
    have hc : L z i ∈ Subalgebra.centralizer F ({x i} : Set (M i)) :=
      hCi (L z) (by
        change L z ∈ C.toSubmodule
        rwa [centralizer_singleton_toSubmodule_eq_ker]) i
    have hr : L z i ∈ (adjointEndomorphism F (x i)).range := ⟨z i, rfl⟩
    have hi := (diagonalAdjoint F (Fin (d i)) (a i) (ha i)).2.1.disjoint
    exact Submodule.disjoint_def.mp hi _ hr hc
  have hPolynomial (y : A) (hy : y ∈ C) (i : ι) : ∃ p : F[X], aeval (x i) p = y i :=
    (diagonalAdjoint F (Fin (d i)) (a i) (ha i)).2.2 (y i) (hCi y hy i)
  have hSpan : Submodule.span F (centralPowers F x) = C.toSubmodule := by
    refine le_antisymm (Submodule.span_le.mpr (centralPowers_subset_centralizer x)) ?_
    intro y hy
    choose p hp using hPolynomial y hy
    rw [← Finset.univ_sum_single y]
    apply Submodule.sum_mem
    intro i _
    rw [← hp i, aeval_eq_sum_range]
    change (LinearMap.single F M i) (∑ n ∈ Finset.range ((p i).natDegree + 1),
      (p i).coeff n • x i ^ n) ∈ _
    rw [map_sum]
    apply Submodule.sum_mem
    intro n _
    apply Submodule.subset_span
    let z : A := Pi.single i (algebraMap F (M i) ((p i).coeff n))
    refine ⟨z, Subalgebra.mem_center_iff.mpr (fun W => ?_), n, ?_⟩
    · funext j
      change W j * z j = z j * W j
      by_cases hji : j = i
      · subst j
        rw [show z i = algebraMap F (M i) ((p i).coeff n) from Pi.single_eq_same i _]
        exact (Algebra.commutes _ _).symm
      · simp [z, hji, Pi.single_eq_of_ne]
    · funext j
      change (Pi.single i ((p i).coeff n • x i ^ n) : A) j = z j * (x j) ^ n
      by_cases hji : j = i
      · subst j
        simp [z, Algebra.smul_def]
      · simp [z, hji, Pi.single_eq_of_ne]
  let D : (∀ i, Fin (d i) → F) →ₐ[F] A := AlgHom.pi fun i =>
    (Matrix.diagonalAlgHom (n := Fin (d i)) (α := F) F).comp (Pi.evalAlgHom F _ i)
  have hD (b : ∀ i, Fin (d i) → F) : D b ∈ C := by
    apply (IdempotentCentralizer.mem_centralizer_singleton_iff F).2
    funext i
    exact (Matrix.commute_diagonal (a i) (b i)).eq
  let D' := D.codRestrict C hD
  have hInj : Injective D' := by
    intro b c h
    funext i
    exact Matrix.diagonal_injective (congrArg (fun t : C => (t : A) i) h)
  have hSurj : Surjective D' := by
    intro y
    choose p hp using hPolynomial (y : A) y.property
    refine ⟨fun i => aeval (a i) (p i), Subtype.ext (funext fun i => ?_)⟩
    change diagonal (aeval (a i) (p i)) = (y : A) i
    rw [← hp i]
    exact (Polynomial.aeval_algHom_apply (Matrix.diagonalAlgHom (n := Fin (d i)) F)
      (a i) (p i)).symm
  exact ⟨hCompl, hSpan, ⟨(AlgEquiv.ofBijective D' ⟨hInj, hSurj⟩).symm⟩⟩

end Langlands.HarmonicAnalysis.UnitConjugation
