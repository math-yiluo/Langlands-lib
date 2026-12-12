import Langlands.Global.SpecialUnitaryResidueVolume
import Langlands.GroupScheme.Examples.HermitianMatrixProduct
import Langlands.GroupScheme.Examples.HermitianMatrixRingCongruence

/-! # Normalized counts in product Hermitian residue charts -/

noncomputable section

open Langlands.GroupScheme.HermitianMatrix Langlands.GroupScheme.SU3Root
open scoped BigOperators NNReal

set_option autoImplicit false

namespace Langlands.Global

variable {A : Type*} [CommRing A] {c : RingInvolution A}
  {I : Type*} {R : I → Type*} [∀ i, CommRing (R i)] {cᵢ : ∀ i, RingInvolution (R i)}
  {ι : Type} [Fintype ι] [DecidableEq ι]

/-- An involution-compatible product chart identifies determinant-one isometries
with the product of those of the projected forms. -/
def hermitianResidueProductEquiv (H : Form c ι) (e : A ≃+* ∀ i, R i)
    (he : ∀ a, e (c.bar a) = (productInvolution cᵢ).bar (e a)) :
    specialUnitarySubgroup H ≃*
      ∀ i, specialUnitarySubgroup ((H.map e.toRingHom he).project i) :=
  (coefficientEquiv e he H).trans (specialUnitaryPiEquiv (H.map e.toRingHom he))

/-- Normalizing the product count over the common residue field with exponent
`(∑ i, f i) * d` agrees with normalizing the factor counts at sizes `q ^ f i`. -/
theorem normalizedFiniteGroupOrder_hermitianProduct [Fintype I] (H : Form c ι)
    (e : A ≃+* ∀ i, R i) (he : ∀ a, e (c.bar a) = (productInvolution cᵢ).bar (e a))
    (q d : ℕ) (f : I → ℕ) :
    normalizedFiniteGroupOrder (specialUnitarySubgroup H) q ((∑ i, f i) * d) =
      ∏ i, normalizedFiniteGroupOrder
        (specialUnitarySubgroup ((H.map e.toRingHom he).project i)) (q ^ f i) d := by
  rw [normalizedFiniteGroupOrder, Nat.card_congr (hermitianResidueProductEquiv H e he).toEquiv,
    Nat.card_pi, Nat.cast_prod]
  simp only [normalizedFiniteGroupOrder, Nat.cast_pow, ← pow_mul, Finset.prod_div_distrib,
    Finset.prod_pow_eq_pow_sum, Finset.sum_mul]

/-- Projection along one of the two split coefficient factors gives the
normalized special linear count. -/
theorem normalizedFiniteGroupOrder_splitHermitian
    {K : Type*} [Field K] [Finite K] {n : ℕ} (H : Form c (Fin (n + 1)))
    (p r : A →+* K) (hr : ∀ a, r a = p (c.bar a))
    (hinj : ∀ a b, p a = p b → r a = r b → a = b)
    (hsurj : ∀ x y, ∃ a, p a = x ∧ r a = y) :
    normalizedFiniteGroupOrder (specialUnitarySubgroup H) (Nat.card K) ((n + 1) ^ 2 - 1) =
      specialUnitaryEulerVolume (n + 1) (Nat.card K) 1 := by
  unfold normalizedFiniteGroupOrder
  rw [Nat.card_congr (splitEquiv H p r hr hinj hsurj).toEquiv]
  exact normalizedFiniteGroupOrder_specialLinear (K := K) n

end Langlands.Global
