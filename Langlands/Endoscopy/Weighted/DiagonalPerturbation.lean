import Langlands.Endoscopy.Weighted.DiagonalJetBound
import Langlands.Endoscopy.Weighted.AffineSpecialization

/-! # Specialization of affine families of diagonal sections -/

noncomputable section

namespace Langlands.Endoscopy.Weighted.DiagonalPencil
open Ngo InvariantCoordinates MvPolynomial

universe u
variable {k K : Type u} [Field k] [Finite k] [Field K] [Algebra k K] [Finite K]
    {n : ℕ} (P : DiagonalPencil k K n) {ι τ : Type*} [Fintype ι]

/-- Affine combination of a base tuple with columns of pairs of functions. -/
def perturb (x : τ → P.Pair) (c : ι → τ → P.Pair) (y : ι → k) (i : τ) : P.Pair :=
  x i + ∑ j, y j • c j i

/-- The first function of a pair, viewed over the splitting field. -/
def firstMap : P.Pair →ₗ[k] P.Patch true :=
  (P.rationalPatch true).val.toLinearMap.comp (LinearMap.fst k _ _)

/-- The base and the columns have the given polynomial representatives
on the first chart. -/
def Models (A : AffineFamily τ (Option Gal(K/k)) ι K) (x : τ → P.Pair)
    (c : ι → τ → P.Pair) : Prop :=
  (∀ i, Ideal.Quotient.mk ((P.chart true).relations n) (A.base i) = P.firstMap (x i)) ∧
  ∀ i j, Ideal.Quotient.mk ((P.chart true).relations n) (A.coeff i j) = P.firstMap (c j i)

variable {P} {A : AffineFamily τ (Option Gal(K/k)) ι K}
    {x : τ → P.Pair} {c c' : ι → τ → P.Pair}

omit [Fintype ι] in
theorem Models.double (h : P.Models A x c)
    (hc : ∀ j i, (c' j i).1 = P.parameter true * (c j i).1) :
    P.Models (A.double none) x (Sum.elim c c') := by
  refine ⟨h.1, ?_⟩
  rintro i (j | j)
  · exact h.2 i j
  · change Ideal.Quotient.mk _ (X none * A.coeff i j) = (c' j i).1.val
    rw [map_mul, h.2, hc]
    rfl

theorem Models.specialize (h : P.Models A x c) (y : ι → k) (i : τ) :
    Ideal.Quotient.mk ((P.chart true).relations n) (A.specialize (algebraMap k K ∘ y) i) =
      P.firstMap (P.perturb x c y i) := by
  rw [AffineFamily.specialize, perturb, map_add, map_sum, map_add, map_sum, h.1]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  rw [map_mul, h.2, map_smul, mul_comm, Algebra.smul_def (y j) (P.firstMap (c j i)),
    IsScalarTower.algebraMap_apply k K (P.Patch true)]
  rfl

section Sections
variable {ρ U V : Type*} [AddCommGroup U] [AddCommGroup V] {D : RootDatum ρ U V}
    [Module.Free ℤ U] [Module.Finite ℤ U] {T : ToralGenerators k D}
    {δ : rootsOfUnity n K →* D.Aut} {m N : ℕ}
    {f : MvPolynomial (Fin (Module.finrank ℤ U)) k}
    {v : Fin (N+1) → Fin (Module.finrank ℤ U) → K} {w u : Fin (Module.finrank ℤ U) → K}
    {x : Fin (Module.finrank ℤ U) → P.Pair} {c : ι → Fin (Module.finrank ℤ U) → P.Pair}

theorem compatible_perturb (hx : Compatible T δ P.onPair x)
    (hc : ∀ j, Compatible T δ P.onPair (c j)) (y : ι → k) :
    Compatible T δ P.onPair (P.perturb x c y) := by
  intro g i
  simp only [perturb, map_add, map_sum, map_smul, hx g, fun j => hc j g i, smul_add,
    Finset.sum_add_distrib, Finset.smul_sum]
  congr 1
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => smul_comm _ _ _

/-- An equivariant perturbation with vanishing jets preserves the prescribed data. -/
theorem OpenSections.perturb [NeZero n] (hx : P.OpenSections T δ m f v w u x)
    (hc : ∀ j, Compatible T δ P.onPair (c j))
    (hs : ∀ j i, c j i ∈ P.sections (m * T.degree i))
    (hj : ∀ j i, P.jetPair (N+1) 1 (c j i) = 0) (y : ι → k) :
    P.OpenSections T δ m f v w u (P.perturb x c y) := by
  apply hx.of_jetPair (compatible_perturb hx.compatible hc y)
  · exact fun i => Submodule.add_mem _ (hx.section_mem i)
      (Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (hs j i))
  · intro i
    simp only [DiagonalPencil.perturb, map_add, map_sum, map_smul, hj, smul_zero,
      Finset.sum_const_zero, add_zero]

end Sections
end Langlands.Endoscopy.Weighted.DiagonalPencil
