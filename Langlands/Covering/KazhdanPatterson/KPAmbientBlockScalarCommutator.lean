import Langlands.Covering.KazhdanPatterson.CoveredLeviCenter
import Langlands.Covering.KazhdanPatterson.CrossBlockCommutator
import Langlands.Covering.KazhdanPatterson.OrderedLeviAssembly
import Langlands.Group.GL.BlockIwahoriDefinitions

/-! # Block scalar commutators from the ambient diagonal law -/

noncomputable section

namespace Langlands.KazhdanPatterson

open GeneralLinear (BlockShape determinant)
open GeneralLinear.Iwasawa (diagonalUnits)

attribute [local instance] trivialCoefficientAction

/-- The ambient cocycle gives the determinant formula for commutators with Levi scalars. -/
def HasKPAmbientBlockScalarCommutator {F A : Type*} [Field F] [CommGroup A] {r : ℕ}
    (B : BlockShape r) (σ : CentralTwoCocycle (GeneralLinear r F) A)
    (H : Fˣ →* Fˣ →* A) (c : ℤ) : Prop :=
  ∀ t, (σ.pullback (B.leviEmbedding F)).centralCommutatorCharacter (B.blockScalarToCenter F t) =
    blockScalarCommutatorCharacter H c B t

variable {F A : Type*} [Field F] [CommGroup A] {r : ℕ}
  (B : BlockShape r) (σ : CentralTwoCocycle (GeneralLinear r F) A)
  (H : Fˣ →* Fˣ →* A) (c : ℤ)
  (hσ : ∀ t u : Fin r → Fˣ, σ (diagonalUnits t, diagonalUnits u) = torusPairing H c t u)
  (hskew : ∀ a b, H b a = (H a b)⁻¹)

include hσ hskew in
private theorem ambientBlockScalar_commutator_diagonal
    (t : Fin B.length → Fˣ) (u : ∀ i : Fin B.length, Fin (B.size i) → Fˣ) :
    (σ.pullback (B.leviEmbedding F)).centralCommutatorCharacter (B.blockScalarToCenter F t)
        (fun i => diagonalUnits (u i)) =
      blockScalarCommutatorCharacter H c B t (fun i => diagonalUnits (u i)) := by
  let x (k : Fin r) := t (B.indexEquiv.symm k).1
  let y := blockDiagonalCoordinates B u
  have hx : B.leviEmbedding F (B.blockScalarToCenter F t).val = diagonalUnits x :=
    Units.ext (B.coe_blockScalar F t)
  have hy : B.leviEmbedding F (fun i => diagonalUnits (u i)) = diagonalUnits y :=
    leviEmbedding_diagonalUnits B u
  have hdetx : diagonalDeterminant x = ∏ i, t i ^ B.size i := by
    simp only [diagonalDeterminant_apply]
    rw [← Equiv.prod_comp B.indexEquiv x, Fintype.prod_sigma]
    simp [x]
  have hdety : diagonalDeterminant y = ∏ j, determinant (diagonalUnits (u j)) := by
    rw [← determinant_diagonalUnits, ← hy, determinant_leviEmbedding_eq_prod]
    rfl
  have hpair : (∏ k, H (x k) (y k)) = ∏ j, H (t j) (determinant (diagonalUnits (u j))) := by
    rw [← Equiv.prod_comp B.indexEquiv (fun k => H (x k) (y k)), Fintype.prod_sigma]
    simp only [x, y, blockDiagonalCoordinates, Equiv.symm_apply_apply, determinant_diagonalUnits,
      diagonalDeterminant_apply, map_prod]
    refine Finset.prod_congr rfl fun i _ => Finset.prod_congr rfl fun j _ => ?_
    exact congrArg (fun z : B.Index => H (t i) (u z.1 z.2))
      (B.indexEquiv.symm_apply_apply ⟨i, j⟩)
  change σ (B.leviEmbedding F (B.blockScalarToCenter F t).val, _) /
    σ (_, B.leviEmbedding F (B.blockScalarToCenter F t).val) = _
  rw [hx, hy, hσ, hσ, ← torusCommutatorPairing_apply, torusCommutatorPairing_eq H hskew,
    hdetx, hdety, hpair, blockScalarCommutatorCharacter_apply, div_eq_mul_inv]

include hσ hskew in
/-- The commutator character of an ambient block scalar is determined by the cocycle
values on the ambient diagonal torus. -/
theorem ambientBlockScalarCommutatorCharacter
    (e : ℕ) (he : (e : F) ≠ 0) (hexp : ∀ a : A, a ^ e = 1) :
    HasKPAmbientBlockScalarCommutator B σ H c := by
  intro t
  let χ := (σ.pullback (B.leviEmbedding F)).centralCommutatorCharacter (B.blockScalarToCenter F t)
  let ψ := blockScalarCommutatorCharacter H c B t
  apply MonoidHom.pi_ext
  intro j g
  let L := leviBlockInclusion (F := F) B j
  have hz : ((χ / ψ).comp L) g = 1 := by
    apply character_eq_one_of_diagonal _ e he hexp
    intro u
    let v := (Pi.mulSingle j u : ∀ i : Fin B.length, Fin (B.size i) → Fˣ)
    have hv : L (diagonalUnits u) = fun i => diagonalUnits (v i) := by
      funext i
      change (Pi.mulSingle j (diagonalUnits u) : B.Levi F) i = diagonalUnits (v i)
      by_cases hi : i = j
      · subst i
        simp [v]
      · simp [v, Pi.mulSingle_eq_of_ne hi]
    change χ (L (diagonalUnits u)) / ψ (L (diagonalUnits u)) = 1
    rw [hv, div_eq_one]
    exact ambientBlockScalar_commutator_diagonal B σ H c hσ hskew t v
  exact div_eq_one.mp hz

include hσ hskew in
/-- In the order with the powered determinant first, the commutator with an ambient block
scalar is the inverse product of Hilbert symbols of the block determinants and scalar entries. -/
theorem ambientCocycleRatio_blockScalar_of_det_power
    (e : ℕ) (he : (e : F) ≠ 0) (hexp : ∀ a : A, a ^ e = 1)
    (m : B.Levi F) (t : Fin B.length → Fˣ) (a : Fˣ)
    (ha : determinant (B.leviEmbedding F m) = a ^ e) :
    σ (B.leviEmbedding F m, B.blockScalar F t) /
      σ (B.blockScalar F t, B.leviEmbedding F m) =
      (∏ j, H (determinant (m j)) (t j))⁻¹ := by
  have h := DFunLike.congr_fun
    (ambientBlockScalarCommutatorCharacter B σ H c hσ hskew e he hexp t) m
  rw [blockScalarCommutatorCharacter_apply, ←
    show determinant (B.leviEmbedding F m) = ∏ j, determinant (m j) from
      determinant_leviEmbedding_eq_prod B m,
    ha, map_pow, hexp, one_zpow, one_mul] at h
  change σ (B.blockScalar F t, B.leviEmbedding F m) /
    σ (B.leviEmbedding F m, B.blockScalar F t) =
      (∏ j, H (t j) (determinant (m j)))⁻¹ at h
  rw [← inv_div, h, inv_inv, ← Finset.prod_inv_distrib]
  exact Finset.prod_congr rfl fun j _ => hskew (determinant (m j)) (t j)

end Langlands.KazhdanPatterson

#check Langlands.KazhdanPatterson.HasKPAmbientBlockScalarCommutator
