import Langlands.BaseChange.CyclicNormLemma
import Langlands.BaseChange.CyclicAlgebraDeterminant

/-! # Hilbert's Theorem 90 for cyclic algebras

For a cyclic `F`-algebra `E` of group `⟨σ⟩` of order `l` (`IsCyclicAlgebra σ l`, which allows
products of fields), a unit whose cyclic product `∏_{i<l} σ^i(x)` is one has the form
`y / σ(y)` for a unit `y`. The proof is the case `n = 1` of part (2) of the norm lemma
`cyclicNormLemma` of Henniart–Lemaire. -/

noncomputable section

set_option autoImplicit false

namespace Langlands.BaseChange

universe u v

variable {F : Type u} [Field F] {E : Type v} [CommRing E] [Algebra F E]
  {σ : E ≃ₐ[F] E} {l : ℕ}

/-- The entry of a `1 × 1` invertible matrix, as a monoid homomorphism. -/
private def entryHom : GeneralLinear 1 E →* E where
  toFun g := (g : Matrix (Fin 1) (Fin 1) E) 0 0
  map_one' := by simp
  map_mul' g h := by
    simp [Matrix.mul_apply]

private theorem entryHom_injective : Function.Injective (entryHom (E := E)) := by
  intro g h hgh
  ext i j
  rw [Subsingleton.elim i 0, Subsingleton.elim j 0]
  exact hgh

/-- Units as invertible `1 × 1` matrices. -/
private def scalarUnit : Eˣ →* GeneralLinear 1 E :=
  Units.map (Matrix.scalar (Fin 1) : E →+* Matrix (Fin 1) (Fin 1) E).toMonoidHom

private theorem entryHom_scalarUnit (x : Eˣ) : entryHom (scalarUnit x) = x := by
  simp [entryHom, scalarUnit]

private theorem entryHom_entrywiseAut (τ : E ≃ₐ[F] E) (g : GeneralLinear 1 E) :
    entryHom (entrywiseAut τ 1 g) = τ (entryHom g) :=
  rfl

private theorem entryHom_cyclicNorm (g : GeneralLinear 1 E) :
    entryHom (cyclicNorm σ l g) = ∏ i ∈ Finset.range l, (σ ^ i) (entryHom g) := by
  induction l with
  | zero => simp
  | succ l ih => rw [cyclicNorm_succ, map_mul, ih, Finset.prod_range_succ, entryHom_entrywiseAut]

/-- Hilbert's Theorem 90 for a cyclic algebra: a unit with trivial cyclic product is a
quotient `y / σ(y)`. -/
theorem IsCyclicAlgebra.exists_unit_div_sigma_eq_of_prod_eq_one (hσ : IsCyclicAlgebra σ l)
    (x : Eˣ) (hx : ∏ i ∈ Finset.range l, (σ ^ i) (x : E) = 1) :
    ∃ y : Eˣ, y / Units.map σ.toMonoidHom y = x := by
  obtain ⟨-, -, h2⟩ := cyclicNormLemma F E σ l 1 hσ
  have hN : cyclicNorm σ l (scalarUnit x) = cyclicNorm σ l (1 : GeneralLinear 1 E) := by
    apply entryHom_injective
    rw [entryHom_cyclicNorm, entryHom_cyclicNorm, entryHom_scalarUnit, hx, map_one]
    simp
  obtain ⟨X, hX⟩ := h2 (scalarUnit x) 1 ⟨1, by rw [inv_one, one_mul, mul_one, hN]⟩
  have hXe := congrArg entryHom hX
  rw [map_mul, map_mul, entryHom_entrywiseAut, entryHom_scalarUnit, map_one] at hXe
  have hinv : entryHom X⁻¹ * entryHom X = 1 := by rw [← map_mul, inv_mul_cancel, map_one]
  have hinv' : entryHom X * entryHom X⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel, map_one]
  let y : Eˣ := ⟨entryHom X, entryHom X⁻¹, hinv', hinv⟩
  have hσy : σ (entryHom X) * σ (entryHom X⁻¹) = 1 := by rw [← map_mul, hinv', map_one]
  refine ⟨y, Units.ext ?_⟩
  rw [div_eq_mul_inv, Units.val_mul]
  change entryHom X * σ (entryHom X⁻¹) = (x : E)
  calc entryHom X * σ (entryHom X⁻¹)
      = entryHom X * (entryHom X⁻¹ * x * σ (entryHom X)) * σ (entryHom X⁻¹) := by
        rw [hXe, mul_one]
    _ = (entryHom X * entryHom X⁻¹) * x * (σ (entryHom X) * σ (entryHom X⁻¹)) := by ring
    _ = (x : E) := by rw [hinv', hσy, one_mul, mul_one]

/-- Hilbert's Theorem 90 for a cyclic algebra, with the hypothesis on the algebra norm. -/
theorem IsCyclicAlgebra.exists_unit_div_sigma_eq_of_algebraNorm_eq_one
    (hσ : IsCyclicAlgebra σ l) (x : Eˣ) (hx : Algebra.norm F (x : E) = 1) :
    ∃ y : Eˣ, y / Units.map σ.toMonoidHom y = x := by
  apply hσ.exists_unit_div_sigma_eq_of_prod_eq_one x
  rw [hσ.prod_powers_eq_algebraMap_norm, hx, map_one]

end Langlands.BaseChange
