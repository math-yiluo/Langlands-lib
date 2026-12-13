import Langlands.Covering.KazhdanPatterson.CoverInducedModulus
import Langlands.Covering.KazhdanPatterson.KPContractingBlockGeometry

/-! # The Weyl factor on a covered Levi chamber -/

noncomputable section

namespace Langlands.KazhdanPatterson

open GeneralLinear BaseChange CoverInduced
open NormalizedTwoCocycle.Extension (projection)
open scoped NNReal

attribute [local instance] trivialCoefficientAction

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {r n : ℕ} (B : BlockShape r)

/-- The product of Weyl factors within the blocks, viewed as a complex scalar. -/
def kpBlockDiscriminantFactor (y : B.Levi F) : ℂ :=
  ∏ i, (kpWeylDiscriminantFactor (y i) : ℂ)

theorem kpBlockDiscriminantFactor_scalar (a : Fin B.length → Fˣ) (y : B.Levi F) :
    kpBlockDiscriminantFactor B (B.blockScalarLevi F a * y) = kpBlockDiscriminantFactor B y := by
  apply Finset.prod_congr rfl
  intro i _
  simp only [Pi.mul_apply, BlockShape.blockScalarLevi_apply, kpWeylDiscriminantFactor,
    weylDiscriminant_scalar_mul]

private theorem weyl_half_modulus (y : B.Levi F)
    (h : residueAbsoluteNNReal F (weylDiscriminant (B.leviEmbedding F y)) =
      (∏ i, residueAbsoluteNNReal F (weylDiscriminant (y i))) *
        ((LocalFieldData.ofInstances F).leviModulus B y : ℝ≥0)⁻¹) :
    (kpWeylDiscriminantFactor (B.leviEmbedding F y) : ℂ) *
      ((LocalFieldData.ofInstances F).leviHalfModulus B y : ℂ) =
      kpBlockDiscriminantFactor B y := by
  let δ := (LocalFieldData.ofInstances F).leviModulus B y
  have he : NNReal.sqrtHom (residueAbsoluteNNReal F (weylDiscriminant (B.leviEmbedding F y))) *
      NNReal.sqrtHom (δ : ℝ≥0) = ∏ i, NNReal.sqrtHom (residueAbsoluteNNReal F
        (weylDiscriminant (y i))) := by
    rw [← map_mul, h, mul_assoc, inv_mul_cancel₀ δ.ne_zero, mul_one, map_prod]
  have hsqrt (u : ℝ≥0) : NNReal.sqrtHom u = NNReal.sqrt u := rfl
  have hs := congrArg (fun x : ℝ≥0 => (x : ℂ)) he
  simp only [NNReal.coe_mul, NNReal.coe_prod, Complex.ofReal_mul, Complex.ofReal_prod,
    hsqrt, Real.coe_sqrt] at hs
  rw [LocalFieldData.leviHalfModulus_apply, Real.coe_sqrt]
  exact hs

variable (σ : CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F))
  (D : LocalSplitData (projection σ)) (hn : (n : F) ≠ 0)

local notation "T" => kpParabolicTriple σ D hn B

set_option maxHeartbeats 1000000 in
/-- The modulus of the covered Levi is the pullback of the linear modulus. -/
theorem kpParabolicTriple_modulus :
    letI := D.topology
    letI := D.isTopologicalGroup
    letI := LocalFieldTopology.generalLinear_locallyCompactSpace F r
    letI := D.locallyCompactSpace
    ∀ m : leviPreimage B σ, ∀ y : B.Levi F, projection σ m.val = B.leviEmbedding F y →
      (T).modulus m = (LocalFieldData.ofInstances F).leviModulus B y := by
  let : T2Space F := LocalFieldTopology.t2Space F
  let : TopologicalSpace σ.Extension := D.topology
  let : IsTopologicalGroup σ.Extension := D.isTopologicalGroup
  let : LocallyCompactSpace (GeneralLinear r F) := LocalFieldTopology.generalLinear_locallyCompactSpace F r
  let : LocallyCompactSpace σ.Extension := D.locallyCompactSpace
  intro m y hm
  let E : B.unipotentRadical F ≃ₜ* (T).U := (B.unipotentAmbientEquivContinuous F).trans
    ((blockParabolicTriple B).radicalLiftContinuousEquiv (projection σ) (kpRadicalSection σ hn B)
      (projection_kpRadicalSection σ hn B) D.continuous_projection (continuous_kpRadicalSection σ D hn B))
  have hE (u : B.unipotentRadical F) : projection σ (E u).val = u.val.val := by
    change projection σ (kpRadicalSection σ hn B (B.unipotentAmbientEquivContinuous F u)) = _
    rw [projection_kpRadicalSection]
    rfl
  exact radical_modulus σ B (T).closed_U E hE ⟨m, (T).normalizes m.property⟩ y hm

set_option maxHeartbeats 1000000 in
/-- On an ordered chamber the inverse half modulus supplies precisely the
cross-block contribution to the ambient Weyl factor. -/
theorem norm_kpBlockDiscriminantFactor_mul_inverseHalfModulus
    {E : Type*} [Field E] [ValuativeRel E] (φ : F →+* E)
    (hφ : ∀ a b, ValuativeRel.vle (φ a) (φ b) ↔ ValuativeRel.vle a b)
    (y : B.Levi F) (s : B.Levi E) (d : Fin r → Eˣ)
    (hd : (B.leviEmbedding E s)⁻¹ * Matrix.GeneralLinearGroup.map φ (B.leviEmbedding F y) *
      B.leviEmbedding E s = Iwasawa.diagonalUnits d)
    (hlt : ∀ i j, B.coordinateBlock i < B.coordinateBlock j →
      ValuativeRel.valuation E (d i : E) < ValuativeRel.valuation E (d j : E)) :
    letI := D.topology
    letI := D.isTopologicalGroup
    letI := LocalFieldTopology.generalLinear_locallyCompactSpace F r
    letI := D.locallyCompactSpace
    ∀ m : leviPreimage B σ, projection σ m.val = B.leviEmbedding F y → ∀ c : ℂ,
      ‖kpBlockDiscriminantFactor B y * (((T).inverseHalfModulus m : ℂ) * c)‖ =
        kpWeylDiscriminantFactor (projection σ m.val) * ‖c‖ := by
  let := D.topology
  let := D.isTopologicalGroup
  let := LocalFieldTopology.generalLinear_locallyCompactSpace F r
  let := D.locallyCompactSpace
  intro m hm c
  let L := LocalFieldData.ofInstances F
  have he : ((T).inverseHalfModulus m : ℂ) = ((L.leviHalfModulus B y)⁻¹ : ℂˣ) := by
    erw [(T).inverseHalfModulus_apply, Units.val_inv_eq_inv_val, L.leviHalfModulus_apply,
      kpParabolicTriple_modulus B σ D hn m y hm]
  have hw := weyl_half_modulus B y
    (weylDiscriminant_eq_block_prod_inv_modulus B φ hφ y s d hd hlt)
  rw [hm, ← hw, he, mul_assoc, ← mul_assoc ((L.leviHalfModulus B y) : ℂ),
    Units.mul_inv, one_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (show 0 ≤ kpWeylDiscriminantFactor (B.leviEmbedding F y) from Real.sqrt_nonneg _)]

end Langlands.KazhdanPatterson
