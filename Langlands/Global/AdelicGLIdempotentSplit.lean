import Langlands.Global.AdelicGLIwasawaWeights

/-!
# Splitting adelic matrices along an idempotent adele

For an idempotent adele `E`, the map `g ↦ E • g + (1 - E) • 1` is an endomorphism of
`GL_r(𝔸_F)` (`idempotentRestrict`). When `E` is `1` at the infinite places and integral at the
finite places, it keeps the components of `g` where `E = 1` and replaces the others by the
identity. Every `g` is the product of its restrictions along `E` and `1 - E`, both restrictions
preserve the upper triangular subgroup and the standard maximal compact subgroup, and the Iwasawa
norms are multiplicative along the splitting (`iwasawaNorm_eq_mul_idempotentRestrict`).
-/

noncomputable section

set_option autoImplicit false

universe u

namespace Langlands.Global.PrimitiveAdelicHeight

open NumberField GeneralLinear

section Matrix

variable {R : Type*} [CommRing R] {n : ℕ}

theorem one_sub_mul_one_sub_of_idempotent {E : R} (hE : E * E = E) : (1 - E) * (1 - E) = 1 - E := by
  have h1 : E * (1 - E) = 0 := by rw [mul_sub, mul_one, hE, sub_self]
  rw [sub_mul, one_mul, h1, sub_zero]

/-- The matrices `E • A + (1 - E) • 1` multiply as `A`. -/
theorem idempotent_smul_add_mul {E : R} (hE : E * E = E) (A B : Matrix (Fin n) (Fin n) R) :
    (E • A + (1 - E) • (1 : Matrix (Fin n) (Fin n) R)) * (E • B + (1 - E) • 1) =
      E • (A * B) + (1 - E) • 1 := by
  have h1 : E * (1 - E) = 0 := by rw [mul_sub, mul_one, hE, sub_self]
  have h2 : (1 - E) * E = 0 := by rw [sub_mul, one_mul, hE, sub_self]
  have h3 := one_sub_mul_one_sub_of_idempotent hE
  simp only [add_mul, mul_add, Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.one_mul,
    Matrix.mul_one, hE, h1, h2, h3, zero_smul, add_zero, zero_add]

/-- A matrix is the product of its restrictions along complementary idempotents. -/
theorem idempotent_smul_add_mul_compl {E : R} (hE : E * E = E) (A : Matrix (Fin n) (Fin n) R) :
    (E • A + (1 - E) • (1 : Matrix (Fin n) (Fin n) R)) * ((1 - E) • A + (1 - (1 - E)) • 1) = A := by
  have h1 : E * (1 - E) = 0 := by rw [mul_sub, mul_one, hE, sub_self]
  have h2 : (1 - E) * E = 0 := by rw [sub_mul, one_mul, hE, sub_self]
  have h3 := one_sub_mul_one_sub_of_idempotent hE
  simp only [sub_sub_cancel, add_mul, mul_add, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    Matrix.one_mul, Matrix.mul_one, hE, h1, h2, h3, zero_smul, add_zero, zero_add]
  rw [← add_smul, sub_add_cancel, one_smul]

end Matrix

variable {F : Type u} [Field F] [NumberField F] {n : ℕ}

/-- The restriction `g ↦ E • g + (1 - E) • 1` of an adelic invertible matrix along an idempotent
adele `E`. -/
def idempotentRestrict (E : Adeles F) (hE : E * E = E) : AdelicGL F n →* AdelicGL F n where
  toFun g :=
    { val := E • g.val + (1 - E) • 1
      inv := E • g.inv + (1 - E) • 1
      val_inv := by rw [idempotent_smul_add_mul hE, g.val_inv, ← add_smul, add_sub_cancel, one_smul]
      inv_val := by rw [idempotent_smul_add_mul hE, g.inv_val, ← add_smul, add_sub_cancel, one_smul] }
  map_one' := Units.ext (by
    change E • (1 : Matrix (Fin n) (Fin n) (Adeles F)) + (1 - E) • 1 = 1
    rw [← add_smul, add_sub_cancel, one_smul])
  map_mul' g h := Units.ext (by
    change E • (g.val * h.val) + (1 - E) • 1 = (E • g.val + (1 - E) • 1) * (E • h.val + (1 - E) • 1)
    rw [idempotent_smul_add_mul hE])

theorem idempotentRestrict_val (E : Adeles F) (hE : E * E = E) (g : AdelicGL F n) :
    (idempotentRestrict E hE g).val = E • g.val + (1 - E) • 1 :=
  rfl

theorem idempotentRestrict_apply (E : Adeles F) (hE : E * E = E) (g : AdelicGL F n) (i j : Fin n) :
    (idempotentRestrict E hE g : Matrix (Fin n) (Fin n) (Adeles F)) i j =
      E * g i j + (1 - E) * (1 : Matrix (Fin n) (Fin n) (Adeles F)) i j := by
  rw [idempotentRestrict_val]
  rfl

theorem one_sub_idempotent {E : Adeles F} (hE : E * E = E) : (1 - E) * (1 - E) = 1 - E :=
  one_sub_mul_one_sub_of_idempotent hE

/-- Every adelic matrix is the product of its restrictions along `E` and `1 - E`. -/
theorem idempotentRestrict_mul_compl (E : Adeles F) (hE : E * E = E) (g : AdelicGL F n) :
    idempotentRestrict E hE g * idempotentRestrict (1 - E) (one_sub_idempotent hE) g = g :=
  Units.ext (idempotent_smul_add_mul_compl hE g.val)

theorem idempotentRestrict_mem_upperTriangularSubgroup (E : Adeles F) (hE : E * E = E)
    {g : AdelicGL F n} (hg : g ∈ upperTriangularSubgroup n (Adeles F)) :
    idempotentRestrict E hE g ∈ upperTriangularSubgroup n (Adeles F) := by
  intro i j hij
  change (idempotentRestrict E hE g : Matrix (Fin n) (Fin n) (Adeles F)) i j = 0
  have hij' : j < i := hij
  have hne : i ≠ j := hij'.ne'
  rw [idempotentRestrict_apply, Matrix.one_apply_ne hne, hg hij, mul_zero, mul_zero, add_zero]

theorem finite_idempotentRestrict_mem_standardIntegral (E : Adeles F) (hE : E * E = E)
    (hE₂ : E.2 ∈ FiniteAdelicGL.integralAdeles F) {g : AdelicGL F n}
    (hg : AdelicGL.finite F n g ∈ FiniteAdelicGL.standardIntegral F n) :
    AdelicGL.finite F n (idempotentRestrict E hE g) ∈ FiniteAdelicGL.standardIntegral F n := by
  rw [FiniteAdelicGL.mem_standardIntegral_iff] at hg ⊢
  have hone (i j : Fin n) :
      ((1 : Matrix (Fin n) (Fin n) (Adeles F)) i j).2 ∈ FiniteAdelicGL.integralAdeles F := by
    rw [Matrix.one_apply]
    split_ifs
    · exact (FiniteAdelicGL.integralAdeles F).one_mem
    · exact (FiniteAdelicGL.integralAdeles F).zero_mem
  have h1E : (1 - E).2 ∈ FiniteAdelicGL.integralAdeles F := (FiniteAdelicGL.integralAdeles F).sub_mem (FiniteAdelicGL.integralAdeles F).one_mem hE₂
  constructor
  · intro i j
    change (E * g i j + (1 - E) * (1 : Matrix (Fin n) (Fin n) (Adeles F)) i j).2 ∈ FiniteAdelicGL.integralAdeles F
    exact (FiniteAdelicGL.integralAdeles F).add_mem ((FiniteAdelicGL.integralAdeles F).mul_mem hE₂ (hg.1 i j))
      ((FiniteAdelicGL.integralAdeles F).mul_mem h1E (hone i j))
  · intro i j
    change (E * g.inv i j + (1 - E) * (1 : Matrix (Fin n) (Fin n) (Adeles F)) i j).2 ∈
      FiniteAdelicGL.integralAdeles F
    exact (FiniteAdelicGL.integralAdeles F).add_mem ((FiniteAdelicGL.integralAdeles F).mul_mem hE₂ (hg.2 i j))
      ((FiniteAdelicGL.integralAdeles F).mul_mem h1E (hone i j))

theorem fst_idempotentRestrict_apply (E : Adeles F) (hE : E * E = E) (g : AdelicGL F n)
    (i j : Fin n) :
    ((idempotentRestrict E hE g : Matrix (Fin n) (Fin n) (Adeles F)) i j).1 =
      E.1 * ((g : Matrix (Fin n) (Fin n) (Adeles F)) i j).1 +
        (1 - E.1) * ((1 : Matrix (Fin n) (Fin n) (Adeles F)) i j).1 :=
  rfl

theorem infinite_idempotentRestrict_of_fst_eq_one (E : Adeles F) (hE : E * E = E) (hE₁ : E.1 = 1)
    (g : AdelicGL F n) :
    AdelicGL.infinite F n (idempotentRestrict E hE g) = AdelicGL.infinite F n g := by
  apply Units.ext
  ext i j
  change ((idempotentRestrict E hE g : Matrix (Fin n) (Fin n) (Adeles F)) i j).1 =
    ((g : Matrix (Fin n) (Fin n) (Adeles F)) i j).1
  rw [fst_idempotentRestrict_apply, hE₁, one_mul, sub_self, zero_mul, add_zero]

theorem infinite_idempotentRestrict_of_fst_eq_zero (E : Adeles F) (hE : E * E = E) (hE₁ : E.1 = 0)
    (g : AdelicGL F n) : AdelicGL.infinite F n (idempotentRestrict E hE g) = 1 := by
  apply Units.ext
  ext i j
  change ((idempotentRestrict E hE g : Matrix (Fin n) (Fin n) (Adeles F)) i j).1 =
    (1 : Matrix (Fin n) (Fin n) (InfiniteAdeleRing F)) i j
  rw [fst_idempotentRestrict_apply, hE₁, zero_mul, zero_add, sub_zero, one_mul, Matrix.one_apply,
    Matrix.one_apply]
  split_ifs <;> rfl

/-- If `E` is `1` at the infinite places and integral at the finite places, the restriction along
`E` preserves the standard maximal compact subgroup. -/
theorem idempotentRestrict_mem_standardCompact (E : Adeles F) (hE : E * E = E) (hE₁ : E.1 = 1)
    (hE₂ : E.2 ∈ FiniteAdelicGL.integralAdeles F) {k : AdelicGL F n} (hk : k ∈ standardCompact F n) :
    idempotentRestrict E hE k ∈ standardCompact F n := by
  rw [mem_standardCompact_iff] at hk ⊢
  rw [infinite_idempotentRestrict_of_fst_eq_one E hE hE₁]
  exact ⟨hk.1, finite_idempotentRestrict_mem_standardIntegral E hE hE₂ hk.2⟩

/-- If `E` is `0` at the infinite places and integral at the finite places, the restriction along
`E` of a matrix with integral finite part lies in the standard maximal compact subgroup. -/
theorem idempotentRestrict_mem_standardCompact_of_fst_eq_zero (E : Adeles F) (hE : E * E = E)
    (hE₁ : E.1 = 0) (hE₂ : E.2 ∈ FiniteAdelicGL.integralAdeles F) {k : AdelicGL F n}
    (hk : AdelicGL.finite F n k ∈ FiniteAdelicGL.standardIntegral F n) :
    idempotentRestrict E hE k ∈ standardCompact F n := by
  rw [mem_standardCompact_iff, infinite_idempotentRestrict_of_fst_eq_zero E hE hE₁]
  exact ⟨(standardInfiniteCompact F n).one_mem, finite_idempotentRestrict_mem_standardIntegral E hE hE₂ hk⟩

/-- **Iwasawa norms along an idempotent splitting.** If `E` is `1` at the infinite places and
integral at the finite places, the Iwasawa norm of `g` is the product of the Iwasawa norms of its
restrictions along `E` and `1 - E`. -/
theorem iwasawaNorm_eq_mul_idempotentRestrict (E : Adeles F) (hE : E * E = E) (hE₁ : E.1 = 1)
    (hE₂ : E.2 ∈ FiniteAdelicGL.integralAdeles F) (i : Fin n) (g : AdelicGL F n) :
    iwasawaNorm F n i g = iwasawaNorm F n i (idempotentRestrict E hE g) *
      iwasawaNorm F n i (idempotentRestrict (1 - E) (one_sub_idempotent hE) g) := by
  have hE'₁ : (1 - E).1 = 0 := by rw [Prod.fst_sub, Prod.fst_one, hE₁, sub_self]
  have hE'₂ : (1 - E).2 ∈ FiniteAdelicGL.integralAdeles F :=
    (FiniteAdelicGL.integralAdeles F).sub_mem (FiniteAdelicGL.integralAdeles F).one_mem hE₂
  obtain ⟨β, κ, rfl, hβ, hκ⟩ := exists_isStandardIwasawaFactorization F n g
  set R := idempotentRestrict E hE (n := n)
  set R' := idempotentRestrict (1 - E) (one_sub_idempotent hE) (n := n)
  have hRβ := idempotentRestrict_mem_upperTriangularSubgroup E hE hβ
  have hR'β := idempotentRestrict_mem_upperTriangularSubgroup (1 - E) (one_sub_idempotent hE) hβ
  have hRκ := idempotentRestrict_mem_standardCompact E hE hE₁ hE₂ hκ
  have hR'κ := idempotentRestrict_mem_standardCompact_of_fst_eq_zero (1 - E)
    (one_sub_idempotent hE) hE'₁ hE'₂ ((mem_standardCompact_iff F n κ).mp hκ).2
  rw [map_mul, map_mul, iwasawaNorm_borel_mul_compact F n i ⟨β, hβ⟩ ⟨κ, hκ⟩,
    iwasawaNorm_borel_mul_compact F n i ⟨R β, hRβ⟩ ⟨R κ, hRκ⟩,
    iwasawaNorm_borel_mul_compact F n i ⟨R' β, hR'β⟩ ⟨R' κ, hR'κ⟩, ← map_mul]
  congr 1
  exact Subtype.ext (idempotentRestrict_mul_compl E hE β).symm

end Langlands.Global.PrimitiveAdelicHeight
