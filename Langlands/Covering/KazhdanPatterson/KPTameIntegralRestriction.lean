import Langlands.BaseChange.CyclicInductionRestriction
import Langlands.BaseChange.AuxiliaryUnramifiedIntegers
import Langlands.LocalField.SuppliedPadicExtension
import Langlands.LocalField.CharZeroPadicRealization
import Langlands.Covering.KazhdanPatterson.KPTorsionCoordinateWeyl

/-! # Integral conjugation to restriction of scalars -/

noncomputable section

namespace Langlands.KazhdanPatterson

open GeneralLinearGroup (integralSubgroup)
open ValuativeRel BaseChange CharZeroLocalField _root_.Matrix

variable {F E : Type} [Field F] [Field E] [Algebra F E]

private theorem restriction_lattice [ValuativeRel F] [ValuativeRel E] {d m : ℕ}
    (b : Module.Basis (Fin d) F E)
    (hb : ∀ x : E, valuation E x ≤ 1 ↔ ∀ i, valuation F (b.repr x i) ≤ 1)
    (w : Fin m → E) : (∀ j, valuation E (w j) ≤ 1) ↔
      ∀ i, valuation F ((restrictionColumnBasis b).equivFun w i) ≤ 1 := by
  have h (i : Fin m) (j : Fin d) :
      (restrictionColumnBasis b).equivFun w (finProdFinEquiv (i,j)) = b.repr (w i) j := by
    rw [Module.Basis.equivFun_apply, restrictionColumnBasis, Module.Basis.repr_reindex_apply,
      Equiv.symm_apply_apply, Module.Basis.smulTower'_repr_mk, Pi.basisFun_repr]
  constructor
  · intro hw k
    obtain ⟨⟨i,j⟩, rfl⟩ := finProdFinEquiv.surjective k
    rw [h]
    exact (hb _).mp (hw i) j
  · intro hw i
    apply (hb _).mpr
    intro j
    rw [← h]
    exact hw _

private theorem integral_of_lattice [ValuativeRel F] {r : ℕ} (k : GeneralLinear r F)
    (hk : ∀ v, (∀ i, valuation F (v i) ≤ 1) ↔ ∀ i, valuation F ((k.val *ᵥ v) i) ≤ 1) :
    k ∈ integralSubgroup (Fin r) (valuation F).integer := by
  have hv (j i : Fin r) : valuation F ((Pi.single j 1 : Fin r → F) i) ≤ 1 := by
    by_cases h : i = j
    · simp [h]
    · simp [Pi.single_eq_of_ne h]
  constructor
  · intro i j
    change valuation F (k.val i j) ≤ 1
    simpa only [mulVec_single_one, col_apply] using (hk _).mp (hv j) i
  · intro i j
    have h := hk ((k⁻¹).val *ᵥ Pi.single j 1)
    rw [mulVec_mulVec, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_mulVec] at h
    change valuation F ((k⁻¹).val i j) ≤ 1
    simpa only [mulVec_single_one, col_apply] using h.mpr (hv j) i

/-- An integral basis gives a common integral conjugator for all operators
represented by extension-linear matrices in a lattice-preserving chart. -/
def KPTameIntegralRestriction (F E : Type) [Field F] [Field E] [Algebra F E]
    [FiniteDimensional F E] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [CharZero F] [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
    [(valuation F).HasExtension (valuation E)] : Prop :=
  let d := Module.finrank F E
  ∃ b : Module.Basis (Fin d) F E,
    (∀ x : E, valuation E x ≤ 1 ↔ ∀ i, valuation F (b.repr x i) ≤ 1) ∧
    ∀ (m : ℕ) (e : (Fin (m * d) → F) ≃ₗ[F] (Fin m → E)),
      (∀ v, (∀ i, valuation F (v i) ≤ 1) ↔ ∀ j, valuation E (e v j) ≤ 1) →
      ∃ k ∈ integralSubgroup (Fin (m * d)) (valuation F).integer,
        ∀ (g : GeneralLinear (m * d) F) (z : GeneralLinear m E),
          (∀ v, e (g.val *ᵥ v) = z.val *ᵥ e v) → k * g * k⁻¹ = restrictionEmbedding b m z

private theorem integral_basis_padic {p : ℕ} [Fact p.Prime] (P : PadicField.{0} p)
    (T : P.TopologicalData) (L : Type) [Field L] [Algebra P.Carrier L]
    [FiniteDimensional P.Carrier L] [ValuativeRel L] [TopologicalSpace L]
    [IsNonarchimedeanLocalField L] (h : letI := T.topology; Continuous (algebraMap P.Carrier L)) :
    ∃ b : Module.Basis (Fin (Module.finrank P.Carrier L)) P.Carrier L,
      ∀ x : L, valuation L x ≤ 1 ↔ ∀ i, b.repr x i ∈ T.Integers := by
  let := Algebra.compHom L (algebraMap (Padic p) P.Carrier)
  let : IsScalarTower (Padic p) P.Carrier L := IsScalarTower.of_algebraMap_eq' rfl
  let := FiniteDimensional.trans (Padic p) P.Carrier L
  let Q := PadicField.ofField (p := p) L
  let S : Q.TopologicalData := LocalField.suppliedPadicExtension T L h
  exact @PadicField.TopologicalData.exists_integralBasis p _ P Q
    (inferInstance : (Algebra P.Carrier L)) (inferInstance : (IsScalarTower (Padic p) P.Carrier L))
    T S (inferInstance : (FiniteDimensional P.Carrier L))

set_option maxHeartbeats 800000 in
theorem kpTameIntegralRestriction [FiniteDimensional F E] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] [ValuativeRel E] [TopologicalSpace E]
    [IsNonarchimedeanLocalField E] [(valuation F).HasExtension (valuation E)] :
    KPTameIntegralRestriction F E := by
  let := kpFactorModuleTopology F E
  have hc : Continuous (algebraMap F E) :=
    IsModuleTopology.continuous_of_linearMap (Algebra.linearMap F E)
  have hbex : ∃ b : Module.Basis (Fin (Module.finrank F E)) F E,
      ∀ x : E, valuation E x ≤ 1 ↔ ∀ i, valuation F (b.repr x i) ≤ 1 :=
    @integral_basis_padic _ _ (padicField F) (topologicalData F) E _
      (inferInstance : (Algebra F E)) (inferInstance : (FiniteDimensional F E)) _ _ _ hc
  obtain ⟨b, hb⟩ := hbex
  refine ⟨b, hb, ?_⟩
  intro m e he
  let B := restrictionColumnBasis (m := m) b
  let a := e.trans B.equivFun
  let k := Matrix.GeneralLinearGroup.toLin.symm (LinearMap.GeneralLinearGroup.ofLinearEquiv a)
  have hk (v) : k.val *ᵥ v = B.equivFun (e v) := by
    change (Matrix.GeneralLinearGroup.toLin k).val v = _
    rw [show Matrix.GeneralLinearGroup.toLin k = _ from
      Matrix.GeneralLinearGroup.toLin.apply_symm_apply (LinearMap.GeneralLinearGroup.ofLinearEquiv a)]
    rfl
  refine ⟨k, integral_of_lattice k (fun v => ?_), ?_⟩
  · rw [hk, he]
    exact restriction_lattice b hb _
  · intro g z hg
    rw [mul_inv_eq_iff_eq_mul]
    apply Units.ext
    apply Matrix.ext_iff_mulVec.mpr
    intro v
    rw [Units.val_mul, Units.val_mul, ← mulVec_mulVec, ← mulVec_mulVec, hk, hk, hg,
      restrictionEmbedding_val, restrictionMatrixAlgHom_eq_toMatrix]
    exact (LinearMap.toMatrix_mulVec_repr B B ((Matrix.toLinAlgEquiv' z.val).restrictScalars F)
      (e v)).symm

end Langlands.KazhdanPatterson
