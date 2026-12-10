import Langlands.BaseChange.TwistedCharacter.CyclicAssociatedCentralizerCenters
import Langlands.BaseChange.GeneralLinearInverseDiscriminantLocalIntegrability
import Langlands.HarmonicAnalysis.UnitConjugation.AdjointDiscriminantDegree
import Langlands.JacquetLanglands.RegularElliptic
import Langlands.LinearAlgebra.MonogenicEmbeddingConjugacy

/-! # Matrices with commutative commutant

Over a nonarchimedean local field of characteristic zero, the commutant of every `n × n`
matrix has dimension at least `n`. A semisimple matrix whose commutant is commutative
generates its commutant, which therefore has dimension exactly `n`; its characteristic
polynomial is its minimal polynomial, and is separable. -/

noncomputable section

open Polynomial Module

namespace Langlands.BaseChange

universe u

variable {F : Type u} [Field F] {n : ℕ}

/-- The commutant of a matrix, made a commutative ring when it is commutative. -/
abbrev centralizerCommRing (a : Matrix (Fin n) (Fin n) F)
    (hcomm : ∀ x ∈ Subalgebra.centralizer F ({a} : Set (Matrix (Fin n) (Fin n) F)),
      ∀ y ∈ Subalgebra.centralizer F ({a} : Set (Matrix (Fin n) (Fin n) F)), x * y = y * x) :
    CommRing (Subalgebra.centralizer F ({a} : Set (Matrix (Fin n) (Fin n) F))) :=
  { (inferInstance : Ring (Subalgebra.centralizer F ({a} : Set (Matrix (Fin n) (Fin n) F))))
    with mul_comm := fun x y => Subtype.ext (hcomm x.1 x.2 y.1 y.2) }

/-- A semisimple matrix with commutative commutant generates its commutant: the dimension
of the commutant is the degree of the minimal polynomial. -/
theorem finrank_centralizer_eq_natDegree_minpoly (a : Matrix (Fin n) (Fin n) F)
    (ha : Module.End.IsSemisimple (Matrix.toLinAlgEquiv' a))
    (hcomm : ∀ x ∈ Subalgebra.centralizer F ({a} : Set (Matrix (Fin n) (Fin n) F)),
      ∀ y ∈ Subalgebra.centralizer F ({a} : Set (Matrix (Fin n) (Fin n) F)), x * y = y * x) :
    finrank F (Subalgebra.centralizer F ({a} : Set (Matrix (Fin n) (Fin n) F))) =
      (minpoly F a).natDegree := by
  classical
  set C := Subalgebra.centralizer F ({a} : Set (Matrix (Fin n) (Fin n) F))
  let : CommRing C := centralizerCommRing a hcomm
  have hcenter : Subalgebra.center F C = ⊤ := by
    ext x
    simp only [Algebra.mem_top, iff_true]
    rw [Subalgebra.mem_center_iff]
    intro y
    exact Subtype.ext (hcomm y.1 y.2 x.1 x.2)
  have htop : Algebra.adjoin F {centralizerElement (F := F) a} = ⊤ := by
    rw [← center_matrixCentralizer_eq_adjoin a ha, hcenter]
  rw [← natDegree_minpoly_of_adjoin_eq_top htop]
  congr 1
  exact (minpoly.algHom_eq C.val Subtype.val_injective _).symm

variable [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] [CharZero F]

/-- Over a nonarchimedean local field of characteristic zero, the commutant of an `n × n`
matrix has dimension at least `n`. -/
theorem le_finrank_centralizer (a : Matrix (Fin n) (Fin n) F) :
    n ≤ finrank F (Subalgebra.centralizer F ({a} : Set (Matrix (Fin n) (Fin n) F))) := by
  let : IsModuleTopology F (Matrix (Fin n) (Fin n) F) :=
    inferInstanceAs (IsModuleTopology F (Fin n → Fin n → F))
  have h := HarmonicAnalysis.UnitConjugation.lieAlgebraRank_le_finrank_centralizer F a
  rwa [lieAlgebraRank_generalLinear] at h

/-- A semisimple matrix with commutative commutant over a nonarchimedean local field of
characteristic zero: its commutant has dimension `n`, and its characteristic polynomial is its
minimal polynomial. -/
theorem charpoly_eq_minpoly_of_centralizer_comm (a : Matrix (Fin n) (Fin n) F)
    (ha : Module.End.IsSemisimple (Matrix.toLinAlgEquiv' a))
    (hcomm : ∀ x ∈ Subalgebra.centralizer F ({a} : Set (Matrix (Fin n) (Fin n) F)),
      ∀ y ∈ Subalgebra.centralizer F ({a} : Set (Matrix (Fin n) (Fin n) F)), x * y = y * x) :
    finrank F (Subalgebra.centralizer F ({a} : Set (Matrix (Fin n) (Fin n) F))) = n ∧
      a.charpoly = minpoly F a := by
  have h1 := finrank_centralizer_eq_natDegree_minpoly a ha hcomm
  have h2 := le_finrank_centralizer a
  have hdvd : minpoly F a ∣ a.charpoly := Matrix.minpoly_dvd_charpoly a
  have hle : (minpoly F a).natDegree ≤ n := by
    have := natDegree_le_of_dvd hdvd a.charpoly_monic.ne_zero
    rwa [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin] at this
  refine ⟨by omega, ?_⟩
  refine eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic (Matrix.isIntegral a))
    a.charpoly_monic hdvd ?_
  rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
  omega

/-- **Regularity from a commutative commutant.** Over a nonarchimedean local field of
characteristic zero, a semisimple invertible matrix with commutative commutant is regular
semisimple. -/
theorem isRegularSemisimple_of_centralizer_comm (γ : GeneralLinear n F)
    (hγ : Module.End.IsSemisimple (Matrix.toLinAlgEquiv' γ.val))
    (hcomm : ∀ x ∈ Subalgebra.centralizer F ({γ.val} : Set (Matrix (Fin n) (Fin n) F)),
      ∀ y ∈ Subalgebra.centralizer F ({γ.val} : Set (Matrix (Fin n) (Fin n) F)), x * y = y * x) :
    JacquetLanglands.IsRegularSemisimple γ := by
  unfold JacquetLanglands.IsRegularSemisimple
  rw [(charpoly_eq_minpoly_of_centralizer_comm γ.val hγ hcomm).2]
  have hsq : Squarefree (minpoly F (Matrix.toLinAlgEquiv' γ.val)) := hγ.minpoly_squarefree
  rw [minpoly.algEquiv_eq] at hsq
  exact PerfectField.separable_iff_squarefree.mpr hsq

end Langlands.BaseChange
