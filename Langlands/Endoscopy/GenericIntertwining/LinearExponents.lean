import Langlands.Endoscopy.GenericIntertwining.LinearGeneration
import Langlands.Endoscopy.GenericIntertwining.BlockHeight
import Langlands.Representation.RankinSelberg.DeterminantSlices

/-! # Determinant exponents of the standard linear Levi -/

noncomputable section
namespace Langlands.Endoscopy.GenericIntertwining.BlockModels

open GeneralLinear ClassicalTits ClassicalTits.Linear ArthurNormalization
open NormalizedIntertwining.Unnormalized LocalFactor.PadicAbelian
open scoped Langlands.PadicField.CanonicalLocalField

universe u
variable {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p) {n : ℕ} (B : BlockShape n)

local notation "T" => F.canonicalTopologicalData

/-- The exponent vector of each determinant in the diagonal coordinates of GL. -/
def determinantWeights (i : Fin B.length) : Lattice n := (TorusGeneration.blockAxis B i).val

theorem determinantWeights_pair (i : Fin B.length) (x : Lattice n) :
    dotProduct (determinantWeights B i) x = ∑ a, x (B.index i a) := by
  rw [dotProduct, ← B.indexEquiv.sum_comp, Fintype.sum_sigma]
  simp [determinantWeights, TorusGeneration.blockAxis, BlockShape.coordinateBlock,
    ite_mul, Finset.sum_ite_irrel]
  rfl

theorem blockHeight_torus (m : B.leviSubgroup F.Carrier) {x : Lattice n} {t : F.Carrierˣ}
    (hm : (frame F n).read m.val = torus .linear F.Carrier x t) (i : Fin B.length) :
    (blockHeight F B m).toAdd i = dotProduct (determinantWeights B i) x * (T).ord t := by
  change m.val.val = Matrix.diagonal (fun j : Fin n => t.val ^ exponent .linear x j) at hm
  have hx (j : Fin n) : exponent .linear x j = x j := by simp [exponent, j.isLt]
  have he : blockDeterminants F B m i = ∏ a, t ^ x (B.index i a) := by
    apply Units.ext
    rw [blockDeterminants_apply, hm, Matrix.submatrix_diagonal _ _ (B.index i).injective,
      Matrix.det_diagonal, Units.coe_prod]
    simp only [Function.comp_apply, Units.val_zpow_eq_zpow_val, hx]
  change ((T).ordUnits (blockDeterminants F B m i)).toAdd = _
  rw [he, map_prod, toAdd_prod, determinantWeights_pair, Finset.sum_mul]
  simp only [map_zpow, toAdd_zpow, smul_eq_mul, (T).ordUnits_apply]

theorem linear_exponents (t : F.Carrierˣ) (ht : (T).ord t = 1) :
    ExponentsMatch (frame F n) (level B) (blockHeight F B)
      (T).residueCardinality (T).residueCardinality t (determinantWeights B) := by
  refine ⟨fun i => (TorusGeneration.blockAxis B i).property, ?_⟩
  intro x hx
  obtain ⟨c, hc⟩ := (realizes B F).2.2 ⟨x, hx⟩
  have hm : (frame F n).read (c t).val = torus .linear F.Carrier x t := hc.1 t
  refine ⟨c t, hm, ?_⟩
  intro s
  simp only [unramifiedCharacter, MonoidHom.coe_mk, OneHom.coe_mk, Units.val_mk0,
    blockHeight_torus F B (c t) hm, ht, mul_one]

theorem continuous_blockHeight : Continuous (blockHeight F B) := by
  have hc : Continuous (fun m : B.leviSubgroup F.Carrier =>
      fun i => (T).ord (blockDeterminants F B m i)) :=
    continuous_pi fun i => (RankinSelberg.continuous_ord_units (T)).comp
      ((continuous_apply i).comp (blockDeterminantsContinuous F B).continuous)
  exact (continuous_of_discreteTopology (f := Multiplicative.ofAdd)).comp hc

end Langlands.Endoscopy.GenericIntertwining.BlockModels
