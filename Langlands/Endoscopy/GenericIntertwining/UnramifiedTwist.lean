import Langlands.Representation.Twist.Definitions
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! # Unramified twists of a representation of a Levi subgroup

For a homomorphism `H : M →* Multiplicative (ι → ℤ)`, in the application the vector
of valuations of the determinants of the blocks of a Levi subgroup, and a real number
`q`, the unramified character `m ↦ q^{-Σ_i s_i H(m)_i}` of `M` for `s ∈ ℂ^ι`, and the
family of twists `π_s = π ⊗ q^{-⟨s, H(·)⟩}` of a representation `π` of `M`.
-/

noncomputable section

namespace Langlands.Endoscopy.GenericIntertwining

universe u v w

/-- The character `m ↦ q^{-Σ_i s_i H(m)_i}`, written `exp(-(Σ_i s_i H(m)_i) log q)`. -/
def unramifiedCharacter {M : Type u} [Group M] {ι : Type w} [Fintype ι]
    (H : M →* Multiplicative (ι → ℤ)) (q : ℝ) (s : ι → ℂ) : M →* ℂˣ where
  toFun m := Units.mk0
    (Complex.exp (-(∑ i, s i * ((Multiplicative.toAdd (H m) i : ℤ) : ℂ)) * (Real.log q : ℂ)))
    (Complex.exp_ne_zero _)
  map_one' := by
    ext
    simp
  map_mul' m m' := by
    ext
    simp only [map_mul, toAdd_mul, Pi.add_apply, Int.cast_add, mul_add,
      Finset.sum_add_distrib, neg_add, add_mul, Complex.exp_add, Units.val_mk0, Units.val_mul]

/-- The twists `π_s(m) = q^{-Σ_i s_i H(m)_i} π(m)` of `π`, for `s ∈ ℂ^ι`. -/
def unramifiedTwist {M : Type u} [Group M] {V : Type v} [AddCommGroup V] [Module ℂ V]
    {ι : Type w} [Fintype ι] (π : Representation ℂ M V) (H : M →* Multiplicative (ι → ℤ))
    (q : ℝ) : (ι → ℂ) → Representation ℂ M V :=
  fun s => Langlands.twist (unramifiedCharacter H q s) π

end Langlands.Endoscopy.GenericIntertwining
