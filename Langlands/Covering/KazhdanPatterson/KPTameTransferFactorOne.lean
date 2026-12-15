import Langlands.Covering.KazhdanPatterson.KPTorsionCoordinateWeyl
import Langlands.Covering.KazhdanPatterson.KPIntegralJordanDecomposition
import Langlands.Covering.KazhdanPatterson.KPStarCharacterTransform
import Langlands.BaseChange.CyclicInductionRestriction
import Langlands.BaseChange.GeneralLinearConjugationInduction

/-! # Absolute transfer factor in torsion coordinates -/

noncomputable section

namespace Langlands.KazhdanPatterson

open GeneralLinear (scalar)
open BaseChange ValuativeRel JacquetLanglands CharZeroLocalField _root_.Matrix _root_.Polynomial Filter
open scoped _root_.Topology

local notation "Δ" => kpWeylDiscriminantFactor

private theorem restriction_column {F E : Type} [Field F] [Field E] [Algebra F E]
    {d m : ℕ} (b : Module.Basis (Fin d) F E) (A : GeneralLinear m E) (v : Fin (m * d) → F) :
    (restrictionColumnBasis (m := m) b).equivFun.symm ((restrictionEmbedding b m A).val *ᵥ v) =
      A.val *ᵥ (restrictionColumnBasis (m := m) b).equivFun.symm v := by
  let B := restrictionColumnBasis (m := m) b
  obtain ⟨w, rfl⟩ := B.equivFun.surjective v
  change B.equivFun.symm ((restrictionEmbedding b m A).val *ᵥ B.equivFun w) =
    A.val *ᵥ B.equivFun.symm (B.equivFun w)
  rw [LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_eq, restrictionEmbedding_val,
    restrictionMatrixAlgHom_eq_toMatrix]
  exact LinearMap.toMatrix_mulVec_repr B B ((Matrix.toLinAlgEquiv' A.val).restrictScalars F) w

/-- The absolute factor for a restriction of scalars is the quotient of the
Weyl factors of the principal part and the original regular element. -/
def KPTameTransferFactorOne (F E : Type) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] [Field E] [Algebra F E] [FiniteDimensional F E]
    [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
    [(valuation F).HasExtension (valuation E)] (d m : ℕ) : Prop :=
  ∀ (y : Eˣ), Algebra.adjoin F {(y : E)} = ⊤ →
    ∀ a : ℕ, valuation F (a : F) = 1 → (y : E) ^ a = 1 →
    ∀ (b : Module.Basis (Fin d) F E) (z : GeneralLinear m E),
      let s := restrictionEmbedding b m (scalar y)
      let u := restrictionEmbedding b m z
      let g := s * u
      IsTopologicalJordanDecomposition (residueChar F) g s u → IsRegularSemisimple g →
      ∀ e : GeneralLinear m E ≃ₜ* glCentralizer s, (∀ w, (e w).val = restrictionEmbedding b m w) →
        Δ u = Δ g * inductionTransferFactorOne b z

set_option maxHeartbeats 1000000 in
theorem kpTameTransferFactorOne {F E : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] [Field E] [Algebra F E] [FiniteDimensional F E]
    [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
    [(valuation F).HasExtension (valuation E)] {d m : ℕ} : KPTameTransferFactorOne F E d m := by
  intro y hy a hva hya b z s u g hj hg e he
  let A : GeneralLinear m E := scalar y * z
  have hgA : g = restrictionEmbedding b m A := (map_mul (restrictionEmbedding b m) _ _).symm
  obtain ⟨l, hl, hpl, hsl⟩ := hj.2.2.1
  let q (j : ℕ) := residueChar F ^ (l.totient * j)
  have hlim : Tendsto (fun j => (e A) ^ q j) atTop (𝓝 (e (scalar y))) := by
    apply tendsto_subtype_rng.mpr
    simp only [Subgroup.coe_pow, he, ← hgA]
    exact hj.tendsto_part (residueChar_prime F).pos hl hpl hsl
  have hlim' : Tendsto (fun j => A ^ q j) atTop (𝓝 (scalar y)) := by
    have hc : Continuous (⇑e.symm) := e.symm.continuous
    simpa only [Function.comp_def, map_pow, e.symm_apply_apply] using
      (hc.tendsto _).comp hlim
  let L := fun _ : Unit => E
  let D := fun _ : Unit => m
  let f := (restrictionColumnBasis (m := m) b).equivFun.symm.trans
    (LinearEquiv.piUnique F (fun _ : Unit => Fin m → E)).symm
  have hx : Function.Surjective (aeval (fun _ : Unit => (y : E)) : F[X] →ₐ[F] (Unit → E)) := by
    intro w
    rw [Algebra.adjoin_singleton_eq_range_aeval] at hy
    obtain ⟨p, hp⟩ := (show w () ∈ (aeval (y : E) : F[X] →ₐ[F] E).range by rw [hy]; trivial)
    refine ⟨p, ?_⟩
    funext i
    cases i
    rw [aeval_pi_apply₂]
    exact hp
  have hw := kpTorsionCoordinateWeyl (F := F) (r := m * d) Unit L D f g (fun _ => A)
    (fun _ => y) hg (by rw [hgA]; exact fun v _ => restriction_column b A v) hx a hva
    (fun _ => Units.ext (by rw [Units.val_pow_eq_pow_val]; exact hya)) q
    (fun _ => pow_pos (residueChar_prime F).pos _) (fun _ => hlim')
  have heq : Δ g = Δ z := by
    rw [Fintype.prod_unique] at hw
    change Δ g = Δ (scalar y * z) at hw
    rw [hw, kpWeylDiscriminantFactor, weylDiscriminant_scalar_mul]
    rfl
  have hn : Δ z ≠ 0 := heq ▸ (kpWeylDiscriminantFactor_pos hg).ne'
  let := kpFactorModuleTopology F E
  rw [inductionTransferFactorOne, TwistedLocalDescent.residueNormalizedAbsoluteValue_norm, heq]
  exact (mul_div_cancel₀ (Δ u) hn).symm

end Langlands.KazhdanPatterson
