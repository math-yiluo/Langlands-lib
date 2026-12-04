import Langlands.BaseChange.CyclicInductionRestriction

/-!
# The Galois matrices of restriction of scalars

For an extension `E/F`, an `F`-basis `b` of `E` and `τ ∈ Aut_F(E)`, the `F`-linear
automorphism `v ↦ τ ∘ v` of `E^m` has a matrix `s_τ ∈ GL_{md}(F)` in the basis of `E^m`
underlying `restrictionEmbedding b m`. The map `τ ↦ s_τ` is a group homomorphism, and
`ι(τ(x)) = s_τ ι(x) s_τ⁻¹` for `x ∈ GL_m(E)`, where `ι = restrictionEmbedding b m` and `τ`
acts entrywise (`entrywiseAut`). This is the realization of the Galois action on the image of
`GL_m(E)` used in Henniart–Herb, *Automorphic induction for GL(n)*, §3 and Appendix A
(printed pp. 139–141, 185–189).
-/

noncomputable section

namespace Langlands.BaseChange

universe u v

variable {F : Type u} [Field F] {E : Type v} [Field E] [Algebra F E] {d : ℕ}
  (b : Module.Basis (Fin d) F E) (m : ℕ)

/-- The `F`-linear endomorphism of `E^m` applying `τ` to every coordinate. -/
def entrywiseLinear (τ : E ≃ₐ[F] E) : Module.End F (Fin m → E) :=
  LinearMap.pi fun i => τ.toLinearMap.comp (LinearMap.proj i)

@[simp] theorem entrywiseLinear_apply (τ : E ≃ₐ[F] E) (w : Fin m → E) (i : Fin m) :
    entrywiseLinear m τ w i = τ (w i) :=
  rfl

/-- `τ ↦ (v ↦ τ ∘ v)` is a monoid homomorphism. -/
def entrywiseLinearHom : (E ≃ₐ[F] E) →* Module.End F (Fin m → E) where
  toFun := entrywiseLinear m
  map_one' := by
    ext w i
    rfl
  map_mul' τ σ := by
    ext w i
    rfl

/-- The Galois matrix `s_τ ∈ GL_{md}(F)`: the matrix of `v ↦ τ ∘ v` in the basis of `E^m`
underlying `restrictionEmbedding b m`. -/
def galoisMatrixHom : (E ≃ₐ[F] E) →* GeneralLinear (m * d) F :=
  (Units.map ((LinearMap.toMatrixAlgEquiv (restrictionColumnBasis (m := m) b)).toMonoidHom.comp
    (entrywiseLinearHom m))).comp toUnits.toMonoidHom

theorem galoisMatrixHom_val (τ : E ≃ₐ[F] E) :
    ((galoisMatrixHom b m τ : GeneralLinear (m * d) F) : Matrix (Fin (m * d)) (Fin (m * d)) F) =
      LinearMap.toMatrixAlgEquiv (restrictionColumnBasis (m := m) b) (entrywiseLinear m τ) :=
  rfl

/-- Conjugating the restriction of `A` by the Galois matrix applies `τ` to the entries
of `A`. -/
theorem restrictionMatrixAlgHom_map_mul (τ : E ≃ₐ[F] E) (A : Matrix (Fin m) (Fin m) E) :
    restrictionMatrixAlgHom b m (A.map τ) *
        LinearMap.toMatrixAlgEquiv (restrictionColumnBasis (m := m) b) (entrywiseLinear m τ) =
      LinearMap.toMatrixAlgEquiv (restrictionColumnBasis (m := m) b) (entrywiseLinear m τ) *
        restrictionMatrixAlgHom b m A := by
  rw [restrictionMatrixAlgHom_eq_toMatrix, restrictionMatrixAlgHom_eq_toMatrix, ← map_mul,
    ← map_mul]
  congr 1
  apply LinearMap.ext
  intro w
  funext i
  change (Matrix.mulVec (A.map τ) (fun j => τ (w j))) i = τ ((Matrix.mulVec A w) i)
  simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, map_sum, map_mul]

/-- **Galois conjugation in the image of `GL_m(E)`.** -/
theorem restrictionEmbedding_entrywiseAut_galoisMatrixHom (τ : E ≃ₐ[F] E) (x : GeneralLinear m E) :
    restrictionEmbedding b m (entrywiseAut τ m x) =
      galoisMatrixHom b m τ * restrictionEmbedding b m x * (galoisMatrixHom b m τ)⁻¹ := by
  rw [eq_mul_inv_iff_mul_eq]
  apply Units.ext
  rw [Units.val_mul, Units.val_mul, restrictionEmbedding_val, restrictionEmbedding_val,
    galoisMatrixHom_val]
  exact restrictionMatrixAlgHom_map_mul b m τ (x : Matrix (Fin m) (Fin m) E)

/-- The Galois matrices have finite order. -/
theorem galoisMatrixHom_pow_orderOf (τ : E ≃ₐ[F] E) :
    galoisMatrixHom b m τ ^ orderOf τ = 1 := by
  rw [← map_pow, pow_orderOf_eq_one, map_one]

end Langlands.BaseChange
