import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! # Differentials of trace powers and moving centralizers -/

noncomputable section
open scoped Topology
namespace Langlands.Endoscopy.Tempered
open Filter

universe f y v j

/-- Trace invariants of degrees `k j + 1` give a transverse submersion
where the corresponding degree `k j` powers form a centralizer basis. -/
def TracePowerFrameStatement : Prop :=
  ∀ {F : Type f} [NontriviallyNormedField F] [CompleteSpace F] [CharZero F]
    {Y : Type y} [NormedAddCommGroup Y] [NormedSpace F Y] [FiniteDimensional F Y]
    {R : Type v} [NormedRing R] [NormedAlgebra F R] [FiniteDimensional F R]
    {J : Type j} [Fintype J] (i : Y →L[F] R) (t : R →ₗ[F] F) (u : J → R) (k : J → ℕ),
    let v := fun w j => u j * i w ^ k j
    let χ := fun w j => t (u j * i w ^ (k j + 1))
    Function.Injective i → (∀ a b, t (a * b) = t (b * a)) →
    (∀ y, (∀ z, t (i y * i z) = 0) → y = 0) →
    (∀ w j, Commute (u j) (i w)) → (∀ w j, v w j ∈ i.range) →
    ∃ C : Y → (J → F) →L[F] Y, Continuous C ∧
      (∀ w b, i (C w b) = ∑ j, b j • v w j) ∧
      ∀ x, (∀ z, i x * i z - i z * i x ∈ i.range) →
        LinearIndependent F (v x) →
        (∀ z, Commute (i z) (i x) → i z ∈ Submodule.span F (Set.range (v x))) →
        Function.Injective (C x) ∧
        (∀ᶠ w in 𝓝 x, ∀ z, Commute (i z) (i w) ↔ z ∈ (C w).range) ∧
        ∃ (d : Y →L[F] Y) (q : Y →L[F] (J → F)),
          (∀ z, i (d z) = i x * i z - i z * i x) ∧ HasStrictFDerivAt χ q x ∧
          (∀ z j, q z j = ((k j + 1 : ℕ) : F) * t (v x j * i z)) ∧
          q.range = ⊤ ∧ q.ker = d.range

end Langlands.Endoscopy.Tempered
