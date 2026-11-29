import Langlands.GroupScheme.Lie.PrimePowerFieldExtension
import Langlands.GroupScheme.Unipotent.RationalPointsProof
import Langlands.GroupScheme.MatrixRepresentationRationalPoints
import Langlands.GroupScheme.Unipotent.GeometricPointsProof
import Mathlib.LinearAlgebra.Matrix.CharP

/-! # Rational points of unipotent groups in positive characteristic

Over a perfect field of characteristic `p`, every rational point of a unipotent affine group of
finite type has order a power of `p`; conversely, a smooth affine group over an algebraically
closed field of characteristic `p` all of whose rational points have `p`-power order is
unipotent.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Matrix

set_option backward.isDefEq.respectTransparency false

namespace Langlands.GroupScheme

variable {k : Type u} [Field k] {p : ℕ} [Fact p.Prime] [CharP k p]

/-- Every rational point of a unipotent affine group of finite type over a perfect field of
characteristic `p` has order a power of `p`. -/
theorem IsUnipotent.exists_pow_prime_pow_eq_one [PerfectField k]
    {G : GroupScheme (Spec (CommRingCat.of k))} [LocallyOfFiniteType G.X.hom]
    [IsAffineHom G.X.hom] (hG : IsUnipotent G) (x : rationalPoints G) :
    ∃ m : ℕ, x ^ (p ^ m) = 1 := by
  obtain ⟨n, ρ, hρ⟩ := exists_mono_matrixRepresentation (G := G)
  have : Mono ρ.hom.hom := hρ
  rcases Nat.eq_zero_or_pos n with hn | hn
  · subst hn
    refine ⟨0, ρ.rationalMatrix_injective ?_⟩
    exact Subsingleton.elim _ _
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  obtain ⟨N, hN⟩ := ((perfectFieldUnipotentRationalPoints k G).1 hG) (Fin n) ρ x
  obtain ⟨m, hm⟩ : ∃ m : ℕ, N ≤ p ^ m :=
    ⟨N, (Nat.lt_pow_self (Fact.out : p.Prime).one_lt).le⟩
  refine ⟨m, ρ.rationalMatrix_injective ?_⟩
  rw [map_pow, map_one]
  apply Units.ext
  have h0 : ((ρ.rationalMatrix x : Matrix (Fin n) (Fin n) k) - 1) ^ (p ^ m) = 0 :=
    pow_eq_zero_of_le hm hN
  rw [sub_pow_char_pow_of_commute p m (Commute.one_right _), one_pow, sub_eq_zero] at h0
  rw [Units.val_pow_eq_pow_val, Units.val_one]
  exact h0

/-- A smooth affine group over an algebraically closed field of characteristic `p` all of
whose rational points have `p`-power order is unipotent. -/
theorem isUnipotent_of_forall_pow_prime_pow_eq_one [IsAlgClosed k]
    (G : GroupScheme (Spec (CommRingCat.of k))) [Smooth G.X.hom] [IsAffineHom G.X.hom]
    (h : ∀ x : rationalPoints G, ∃ n : ℕ, x ^ (p ^ n) = 1) : IsUnipotent G := by
  let : IsReduced G.X.left :=
    Langlands.AlgebraicGeometry.SmoothReducedProof.isReduced_of_smooth_over_field k _ G.X.hom
  apply (perfectFieldUnipotentRationalPoints k G).2
    (isIso_of_forall_rationalPoint_factors G)
  intro n _ _ ρ g
  by_cases hn : IsEmpty n
  · let : IsEmpty n := hn
    exact ⟨1, Subsingleton.elim _ _⟩
  let : Nonempty n := not_isEmpty_iff.mp hn
  obtain ⟨m, hm⟩ := h g
  have hρ := congrArg ρ.rationalMatrix hm
  rw [map_pow, map_one] at hρ
  refine ⟨p ^ m, ?_⟩
  rw [sub_pow_char_pow_of_commute p m (Commute.one_right _), one_pow]
  apply sub_eq_zero.mpr
  exact congrArg (fun A : Matrix.GeneralLinearGroup n k => (A : Matrix n n k)) hρ

end Langlands.GroupScheme
