import Langlands.Covering.KazhdanPatterson.KPAdjustedCommutator
import Langlands.BaseChange.IntegralRestrictionMultiplication
import Langlands.BaseChange.CyclicInductionLeviRestriction
import Langlands.ClassFieldTheory.Local.Norms

/-! # The adjusted pairing on a field torus -/

noncomputable section

namespace Langlands.KazhdanPatterson.KPCommutatorData

open GeneralLinear (BlockShape determinant scalar scalarToCenter)
open GeneralLinear.Iwasawa (diagonalUnits)
open BaseChange LocalClassField Module

variable {F A E K : Type} [Field F] [CommGroup A] {H : Fˣ →* Fˣ →* A}
  (D : KPCommutatorData H) [Field E] [Algebra F E] {d m : ℕ}

private theorem left_mul_commute (b : Basis (Fin d) F E) (x y : Eˣ) :
    Commute (multiplicationMatrix b x) (multiplicationMatrix b y) :=
  (Commute.all x y).map (Units.map (Algebra.leftMulMatrix b).toMonoidHom)

/-- The pairing induced by the regular representation of a finite field extension. -/
def fieldPairing (E : Type) [Field E] [Algebra F E] [FiniteDimensional F E] : Eˣ →* Eˣ →* A :=
  let b := Module.finBasis F E
  MonoidHom.mk' (fun x => MonoidHom.mk' (fun y =>
    D.adjusted (multiplicationMatrix b x) (multiplicationMatrix b y))
    (fun y z => by
      rw [show multiplicationMatrix b (y * z) = multiplicationMatrix b y *
        multiplicationMatrix b z from map_mul (Units.map (Algebra.leftMulMatrix b).toMonoidHom) y z]
      exact D.mul_right (left_mul_commute b x y) (left_mul_commute b x z)))
    (fun x y => MonoidHom.ext fun z => by
      change D.adjusted (multiplicationMatrix b (x * y)) (multiplicationMatrix b z) =
        D.adjusted (multiplicationMatrix b x) (multiplicationMatrix b z) *
          D.adjusted (multiplicationMatrix b y) (multiplicationMatrix b z)
      rw [show multiplicationMatrix b (x * y) = multiplicationMatrix b x *
        multiplicationMatrix b y from map_mul (Units.map (Algebra.leftMulMatrix b).toMonoidHom) x y]
      exact D.mul_left (left_mul_commute b x z) (left_mul_commute b y z))

theorem fieldPairing_apply [FiniteDimensional F E] (b : Basis (Fin d) F E) (x y : Eˣ) :
    D.fieldPairing E x y = D.adjusted (multiplicationMatrix b x) (multiplicationMatrix b y) := by
  have hd : finrank F E = d := by simpa using finrank_eq_card_basis b
  subst d
  let c := Module.finBasis F E
  let g : GeneralLinear (finrank F E) F :=
    ⟨b.toMatrix c, c.toMatrix b, b.toMatrix_mul_toMatrix_flip c, c.toMatrix_mul_toMatrix_flip b⟩
  have he (z : Eˣ) : g * multiplicationMatrix c z * g⁻¹ = multiplicationMatrix b z := by
    apply Units.ext
    change b.toMatrix c * Algebra.leftMulMatrix c (z : E) * c.toMatrix b =
      Algebra.leftMulMatrix b (z : E)
    simp [Algebra.leftMulMatrix_apply]
  exact (D.conj g (left_mul_commute c x y)).symm.trans (by rw [he, he])

theorem fieldPairing_swap [FiniteDimensional F E] (x y : Eˣ) :
    D.fieldPairing E y x = (D.fieldPairing E x y)⁻¹ := D.swap _ _

private def equalShape (m : ℕ) (hd : 0 < d) : BlockShape (m * d) :=
  ⟨m, fun _ => d, fun _ => hd, by simp⟩

private theorem equalShape_index (hd : 0 < d) (i : Fin m) (a : Fin d) :
    (equalShape m hd).index i a = finProdFinEquiv (i, a) := by
  apply Fin.ext
  change ((finSigmaFinEquiv (n := fun _ : Fin m => d) ⟨i, a⟩ : Fin (∑ _ : Fin m, d)) : ℕ) =
    a.val + d * i.val
  rw [finSigmaFinEquiv_apply]
  simp [mul_comm, add_comm]

private theorem restriction_diagonal (b : Basis (Fin d) F E) (hd : 0 < d) (t : Fin m → Eˣ) :
    restrictionEmbedding b m (diagonalUnits t) =
      (equalShape m hd).leviEmbedding F (fun i => multiplicationMatrix b (t i)) := by
  apply Units.ext
  apply Matrix.ext
  intro p q
  obtain ⟨⟨i, a⟩, rfl⟩ := (finProdFinEquiv : Fin m × Fin d ≃ Fin (m * d)).surjective p
  obtain ⟨⟨j, c⟩, rfl⟩ := (finProdFinEquiv : Fin m × Fin d ≃ Fin (m * d)).surjective q
  rw [restrictionEmbedding_apply_finProd, ← equalShape_index hd, ← equalShape_index hd]
  change Algebra.leftMulMatrix b (Matrix.diagonal (fun k => (t k : E)) i j) a c = _
  by_cases hij : i = j
  · subst j
    rw [Matrix.diagonal_apply_eq]
    exact ((equalShape m hd).leviEmbedding_apply_same F (fun i => multiplicationMatrix b (t i)) i a c).symm
  · rw [Matrix.diagonal_apply_ne _ hij, map_zero]
    exact ((equalShape m hd).leviEmbedding_apply_ne F (fun i => multiplicationMatrix b (t i)) a c hij).symm

theorem restriction_diagonal_pair [FiniteDimensional F E] (b : Basis (Fin d) F E)
    (hm : 0 < m) (t u : Fin m → Eˣ) :
    D.adjusted (restrictionEmbedding b m (diagonalUnits t))
      (restrictionEmbedding b m (diagonalUnits u)) = ∏ i, D.fieldPairing E (t i) (u i) := by
  have hd : 0 < d := by simpa [finrank_eq_card_basis b] using (finrank_pos (R := F) (M := E))
  rw [restriction_diagonal b hd, restriction_diagonal b hd, D.blocks (Nat.mul_pos hm hd)]
  exact Finset.prod_congr rfl fun i _ => (D.fieldPairing_apply b (t i) (u i)).symm

private theorem restriction_scalar [FiniteDimensional F E] (b : Basis (Fin d) F E)
    (hm : 0 < m) (g : GeneralLinear m E) (y : Eˣ) :
    D.adjusted (restrictionEmbedding b m g) (restrictionEmbedding b m (scalar y)) =
      D.fieldPairing E (determinant g) y := by
  have hc (z : GeneralLinear m E) :
      Commute (restrictionEmbedding b m z) (restrictionEmbedding b m (scalar y)) :=
    (show Commute z (scalar y) from (Matrix.GeneralLinearGroup.scalar_commute y z).symm).map _
  let χ : GeneralLinear m E →* A := MonoidHom.mk' (fun z =>
    D.adjusted (restrictionEmbedding b m z) (restrictionEmbedding b m (scalar y)))
    (fun z w => by rw [map_mul, D.mul_left (hc z) (hc w)])
  let η : GeneralLinear m E →* A := ((D.fieldPairing E).flip y).comp determinant
  have hinv : (D.exponent : E) ≠ 0 := by
    simpa using (show algebraMap F E (D.exponent : F) ≠ 0 from (map_ne_zero_iff _ (algebraMap F E).injective).mpr D.invertible)
  suffices (χ / η) g = 1 from div_eq_one.mp this
  apply character_eq_one_of_diagonal _ D.exponent hinv D.kills
  intro t
  apply div_eq_one.mpr
  change D.adjusted (restrictionEmbedding b m (diagonalUnits t))
      (restrictionEmbedding b m (scalar y)) = (D.fieldPairing E).flip y (determinant (diagonalUnits t))
  rw [← diagonalUnits_const_eq_scalar, D.restriction_diagonal_pair b hm,
    determinant_diagonalUnits, diagonalDeterminant_apply, map_prod]
  rfl

private theorem multiplication_scalar (b : Basis (Fin d) F E) (y : Fˣ) :
    multiplicationMatrix b (Units.map (algebraMap F E) y) = scalar y :=
  Units.ext ((Algebra.leftMulMatrix b).commutes (y : F))

/-- The projection formula for restriction through a tower of finite extensions. -/
theorem fieldPairing_norm [Field K] [Algebra F K] [Algebra K E] [IsScalarTower F K E]
    [FiniteDimensional F K] [FiniteDimensional F E] [FiniteDimensional K E] (a : Eˣ) (y : Kˣ) :
    D.fieldPairing E a (Units.map (algebraMap K E) y) = D.fieldPairing K (normUnits K E a) y := by
  let b := Module.finBasis F K
  let c := Module.finBasis K E
  have hdet : determinant (multiplicationMatrix c a) = normUnits K E a :=
    Units.ext (Algebra.norm_eq_matrix_det c (a : E)).symm
  rw [D.fieldPairing_apply (restrictionTowerBasis b c),
    ← restrictionEmbedding_eq_multiplicationMatrix, ← restrictionEmbedding_eq_multiplicationMatrix,
    multiplication_scalar, D.restriction_scalar b finrank_pos, hdet]

theorem fieldPairing_base (a y : Fˣ) : D.fieldPairing F a y = (H a y)⁻¹ := by
  let b := Module.finBasis F F
  have hdet : determinant (multiplicationMatrix b y) = y := by
    apply Units.ext
    exact (Algebra.norm_eq_matrix_det b (y : F)).symm.trans (by rw [Algebra.norm_self]; rfl)
  have he : multiplicationMatrix b a = scalar a := multiplication_scalar b a
  rw [D.fieldPairing_apply b, he, D.scalar_left, hdet]

end Langlands.KazhdanPatterson.KPCommutatorData
