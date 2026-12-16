import Mathlib.RingTheory.LaurentSeries
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.Algebra.Module.Lattice
import Mathlib.GroupTheory.QuotientGroup.Defs

/-! # Points of the affine Springer fibre of the general linear group -/

noncomputable section

universe u

namespace Langlands.Ngo.LinearSpringer

open Matrix

variable (K : Type u) [Field K] (n : ℕ)

/-- `GL_n(K[[t]])` as a subgroup of `GL_n(K((t)))`. -/
def integralGL : Subgroup (GL (Fin n) (LaurentSeries K)) :=
  (GeneralLinearGroup.map (algebraMap (PowerSeries K) (LaurentSeries K))).range

/-- The cosets `g GL_n(K[[t]])` in `GL_n(K((t)))`: the points of the affine Grassmannian
of `GL_n` over the field `K`. -/
abbrev Grassmannian := GL (Fin n) (LaurentSeries K) ⧸ integralGL K n

variable {K n}

/-- A matrix over `K((t))` whose entries lie in `K[[t]]`. -/
def HasIntegralEntries (A : Matrix (Fin n) (Fin n) (LaurentSeries K)) : Prop :=
  A ∈ Set.range (algebraMap (PowerSeries K) (LaurentSeries K)).mapMatrix

/-- Reduction of a matrix over `K[[t]]` modulo `t`. -/
def reduction (A : Matrix (Fin n) (Fin n) (PowerSeries K)) : Matrix (Fin n) (Fin n) K :=
  A.map PowerSeries.constantCoeff

/-- A square matrix over a field is regular when its centralizer has dimension `n`,
the smallest possible value. -/
def IsRegularMatrix (A : Matrix (Fin n) (Fin n) K) : Prop :=
  Module.finrank K (Subalgebra.centralizer K ({A} : Set (Matrix (Fin n) (Fin n) K))) = n

/-- The matrix `ad(g)⁻¹ γ = g⁻¹ γ g` over `K((t))`. -/
def adInv (g : GL (Fin n) (LaurentSeries K)) (γ : Matrix (Fin n) (Fin n) (PowerSeries K)) :
    Matrix (Fin n) (Fin n) (LaurentSeries K) :=
  ((g⁻¹ : GL (Fin n) (LaurentSeries K)) : Matrix (Fin n) (Fin n) (LaurentSeries K)) *
    γ.map (algebraMap (PowerSeries K) (LaurentSeries K)) * g

/-- The cosets `g GL_n(K[[t]])` such that `ad(g)⁻¹ γ` has entries in `K[[t]]`. -/
def springerPoints (γ : Matrix (Fin n) (Fin n) (PowerSeries K)) : Set (Grassmannian K n) :=
  {c | ∃ g : GL (Fin n) (LaurentSeries K), (g : Grassmannian K n) = c ∧
    HasIntegralEntries (adInv g γ)}

/-- The cosets `g GL_n(K[[t]])` such that `ad(g)⁻¹ γ` has entries in `K[[t]]` and a regular
reduction modulo `t`. -/
def regularSpringerPoints (γ : Matrix (Fin n) (Fin n) (PowerSeries K)) :
    Set (Grassmannian K n) :=
  {c | ∃ g : GL (Fin n) (LaurentSeries K), (g : Grassmannian K n) = c ∧
    ∃ δ : Matrix (Fin n) (Fin n) (PowerSeries K),
      δ.map (algebraMap (PowerSeries K) (LaurentSeries K)) = adInv g γ ∧
        IsRegularMatrix (reduction δ)}

/-- The invertible matrices commuting with a given square matrix. -/
def centralizerGL {R : Type*} [CommRing R] (γ : Matrix (Fin n) (Fin n) R) :
    Subgroup (GL (Fin n) R) where
  carrier := {g | Commute (g : Matrix (Fin n) (Fin n) R) γ}
  mul_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq, Units.val_mul] at *
    exact ha.mul_left hb
  one_mem' := by simp
  inv_mem' {a} ha := by
    simp only [Set.mem_ofPred_eq] at *
    exact ha.units_inv_left

/-- The centralizer of `γ` in `GL_n(K((t)))` modulo its elements with entries in `K[[t]]`. -/
abbrev localPicard (γ : Matrix (Fin n) (Fin n) (PowerSeries K)) :=
  centralizerGL (γ.map (algebraMap (PowerSeries K) (LaurentSeries K))) ⧸
    (integralGL K n).subgroupOf
      (centralizerGL (γ.map (algebraMap (PowerSeries K) (LaurentSeries K))))

variable (K n)

/-- The standard lattice `K[[t]]^n` in `K((t))^n`. -/
def standardLattice : Submodule (PowerSeries K) (Fin n → LaurentSeries K) :=
  LinearMap.range (LinearMap.pi fun i : Fin n =>
    (Algebra.linearMap (PowerSeries K) (LaurentSeries K)).comp (LinearMap.proj i))

variable {K n}

/-- The lattice `g K[[t]]^n` in `K((t))^n`. -/
def latticeOf (g : GL (Fin n) (LaurentSeries K)) :
    Submodule (PowerSeries K) (Fin n → LaurentSeries K) :=
  (standardLattice K n).map
    ((Matrix.mulVecLin (g : Matrix (Fin n) (Fin n) (LaurentSeries K))).restrictScalars
      (PowerSeries K))

end Langlands.Ngo.LinearSpringer
