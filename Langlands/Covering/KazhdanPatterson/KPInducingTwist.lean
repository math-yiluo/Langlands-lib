import Langlands.Covering.KazhdanPatterson.KPScalarPowerValues
import Langlands.Covering.KazhdanPatterson.KPWeylStabilizer
import Langlands.Covering.KazhdanPatterson.KPSegmentBlockScalar
import Langlands.Covering.KazhdanPatterson.OrderedLeviAssembly
import Langlands.Covering.KazhdanPatterson.Torus
import Langlands.Group.GL.BlockIwahoriDefinitions

/-! # Norms of twists on block scalars -/

noncomputable section

namespace Langlands.KazhdanPatterson.InducingScalar

open GeneralLinear (BlockShape scalar determinant)
open GeneralLinear.Iwasawa (diagonalUnits)
open NormalizedTwoCocycle.Extension (projection projection_surjective sectionMap)

attribute [local instance] trivialCoefficientAction

variable {F : Type*} [Field F] {r n : ℕ}
  (σ : CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F))

private theorem diagonal_norm (hn : (n : F) ≠ 0) (hr : 0 < r) (χ : σ.Extension →* ℂˣ) :
    ∃ ψ : Fˣ →* ℝˣ, ∀ (x : σ.Extension) (d : Fin r → Fˣ), projection σ x = diagonalUnits d →
      ‖(χ x : ℂ)‖ = (ψ (determinant (projection σ x)) : ℝ) := by
  let η := (Units.map (normHom : ℂ →*₀ ℝ).toMonoidHom).comp χ
  have hk : (projection σ).ker ≤ η.ker := by
    intro x hx
    apply Units.ext
    change ‖(χ x : ℂ)‖ = 1
    apply Complex.norm_eq_one_of_pow_eq_one (n := n) _ (fun h => hn (by rw [h, Nat.cast_zero]))
    rw [← Units.val_pow_eq_pow_val, ← map_pow,
      σ.ker_projection_pow n (fun a => Subtype.ext a.property) x hx, map_one, Units.val_one]
  let p := projection σ
  have hs := projection_surjective σ
  let ξ := p.liftOfSurjective hs ⟨η, hk⟩
  have he (x : σ.Extension) : ξ (projection σ x) = η x :=
    p.liftOfRightInverse_comp_apply _ (Function.rightInverse_surjInv hs) ⟨η, hk⟩ x
  let i : Fin r := ⟨0, hr⟩
  let ψ := (ξ.comp diagonalUnits).comp (MonoidHom.mulSingle (fun _ : Fin r => Fˣ) i)
  have hψ (j : Fin r) (a : Fˣ) : ξ (diagonalUnits (Pi.mulSingle j a)) = ψ a := by
    have h := congrArg ξ (permutation_inv_mul_diagonalUnits_mul (Equiv.swap i j) (Pi.mulSingle i a))
    rw [map_mul, map_mul, map_inv, Pi.mulSingle_comp_equiv, Equiv.symm_swap,
      Equiv.swap_apply_left, mul_comm _ (ξ _), ← mul_assoc, mul_inv_cancel, one_mul] at h
    exact h.symm
  refine ⟨ψ, fun x d hx => ?_⟩
  change (η x : ℝ) = _
  rw [← he, hx, determinant_diagonalUnits, diagonalDeterminant_apply, map_prod]
  have hd : (∏ j, Pi.mulSingle j (d j) : Fin r → Fˣ) = d := Finset.univ_prod_mulSingle d
  conv_lhs => rw [← hd, ← MonoidHom.comp_apply, map_prod]
  simp only [MonoidHom.comp_apply, hψ]

theorem block_projection (B : BlockShape r) (i : Fin B.length) (u : Fˣ) :
    B.leviEmbedding F (leviBlockInclusion B i (scalar u)) = B.blockScalar F (Pi.mulSingle i u) := by
  apply congrArg (B.leviEmbedding F)
  funext j
  rw [leviBlockInclusion, MonoidHom.mulSingle_apply, B.blockScalarLevi_apply]
  by_cases h : j = i
  · subst j; simp
  · rw [Pi.mulSingle_eq_of_ne h, Pi.mulSingle_eq_of_ne h, map_one]

/-- The same positive real factor per coordinate works for every shape. -/
theorem exists_twist_factor (hn : (n : F) ≠ 0) (hr : 0 < r) (χ : σ.Extension →* ℂˣ) (u : Fˣ) :
    ∃ t : ℝ, 0 < t ∧ ‖(χ (scalarPowerLift σ n u) : ℂ)‖ = t ^ r ∧
      ∀ (B : BlockShape r) (i : Fin B.length) (x : σ.Extension),
        projection σ x = B.blockScalar F (Pi.mulSingle i (u ^ n)) → ‖(χ x : ℂ)‖ = t ^ B.size i := by
  obtain ⟨ψ, hψ⟩ := diagonal_norm σ hn hr χ
  refine ⟨(ψ (u ^ n) : ℝ), ?_, ?_, ?_⟩
  · let i : Fin r := ⟨0, hr⟩
    let d : Fin r → Fˣ := Pi.mulSingle i (u ^ n)
    have he := hψ (sectionMap σ (diagonalUnits d)) d rfl
    rw [NormalizedTwoCocycle.Extension.projection_sectionMap, determinant_diagonalUnits,
      diagonalDeterminant_apply, Fintype.prod_pi_mulSingle'] at he
    rw [← he]
    exact norm_pos_iff.mpr (Units.ne_zero _)
  · rw [hψ _ (fun _ => u ^ n) (by rw [projection_scalarPowerLift]; rfl),
      projection_scalarPowerLift, Matrix.GeneralLinearGroup.det_scalar, Fintype.card_fin,
      map_pow, Units.val_pow_eq_pow_val]
  · intro B i x hx
    let a : Fin B.length → Fˣ := Pi.mulSingle i (u ^ n)
    have hd : projection σ x = diagonalUnits (fun j => a (B.indexEquiv.symm j).1) := by
      rw [hx]; apply Units.ext; rw [B.coe_blockScalar]; rfl
    rw [hψ _ _ hd, hx, ← block_projection, determinant_leviEmbedding_eq_prod, Finset.prod_eq_single i]
    · rw [blockDeterminants_apply, leviBlockInclusion, MonoidHom.mulSingle_apply, Pi.mulSingle_eq_same,
        Matrix.GeneralLinearGroup.det_scalar, Fintype.card_fin, map_pow, Units.val_pow_eq_pow_val]
    · intro j _ hj
      rw [blockDeterminants_apply, leviBlockInclusion, MonoidHom.mulSingle_apply,
        Pi.mulSingle_eq_of_ne hj, map_one]
    · simp

end Langlands.KazhdanPatterson.InducingScalar
