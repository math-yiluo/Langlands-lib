import Langlands.BaseChange.CompactSlopeDeterminantCutoff
import Langlands.BaseChange.CyclicInductionMultiplicationDiscriminant
import Langlands.BaseChange.PadicSubfieldNormalization

/-! # The compact slope of a multiplication matrix -/

noncomputable section

set_option autoImplicit false

namespace Langlands.BaseChange

open GeneralLinear ValuativeRel

universe u v

section IntegralMultiplication

variable {F : Type u} [Field F] [ValuativeRel F]
  {K : Type v} [Field K] [Algebra F K] {n : ℕ}

private theorem multiplicationMatrix_coeff_integral (B : Module.Basis (Fin n) F K)
    {z : Kˣ} (hz : IsIntegral (valuation F).integer (z : K)) (i : ℕ) :
    (multiplicationMatrix B z).val.charpoly.coeff i ∈ (valuation F).integer := by
  have h : IsIntegral (valuation F).integer (multiplicationMatrix B z).val :=
    hz.map ((Algebra.leftMulMatrix B).restrictScalars (valuation F).integer)
  exact (Valuation.integer.integers (valuation F)).isIntegral_iff_v_le_one.mp
    (Langlands.LinearAlgebra.isIntegral_charpoly_coeff h i)

private theorem hasUnitRoots_multiplicationMatrix_of_integral (B : Module.Basis (Fin n) F K)
    (z : Kˣ) (hz : IsIntegral (valuation F).integer (z : K))
    (hzinv : IsIntegral (valuation F).integer (↑(z⁻¹) : K)) :
    HasUnitRoots (multiplicationMatrix B z).val.charpoly := by
  have hdet (w : Kˣ) (hw : IsIntegral (valuation F).integer (w : K)) :
      valuation F ((determinant (multiplicationMatrix B w) : Fˣ) : F) ≤ 1 := by
    have h := (Valuation.mem_integer_iff _ _).mp (multiplicationMatrix_coeff_integral B hw 0)
    change valuation F (multiplicationMatrix B w).val.det ≤ 1
    simpa only [Matrix.det_eq_sign_charpoly_coeff, map_mul, map_pow, Valuation.map_neg,
      map_one, one_pow, one_mul] using h
  have hz₀ := hdet z hz
  have hzi := hdet z⁻¹ hzinv
  let a := determinant (multiplicationMatrix B z)
  have hzi' : valuation F ((a⁻¹ : Fˣ) : F) ≤ 1 := by
    convert hzi using 2
    simp only [a, multiplicationMatrix, map_inv]
  have hdet₀ : valuation F (a : F) = 1 := by
    apply le_antisymm hz₀
    calc
      1 = valuation F ((a : F) * ((a⁻¹ : Fˣ) : F)) := by
        rw [← Units.val_mul, mul_inv_cancel, Units.val_one, map_one]
      _ = valuation F (a : F) * valuation F ((a⁻¹ : Fˣ) : F) := map_mul _ _ _
      _ ≤ valuation F (a : F) * 1 := mul_le_mul_right hzi' _
      _ = valuation F (a : F) := mul_one _
  refine ⟨fun i => multiplicationMatrix_coeff_integral B hz i, ?_⟩
  change valuation F (multiplicationMatrix B z).val.det = 1 at hdet₀
  simpa only [Matrix.det_eq_sign_charpoly_coeff, map_mul, map_pow, Valuation.map_neg,
    map_one, one_pow, one_mul] using hdet₀

omit [ValuativeRel F] in
private theorem scalar_mul_pow_multiplicationMatrix (B : Module.Basis (Fin n) F K)
    (c : Fˣ) (z : Kˣ) (b : ℕ) :
    GeneralLinear.scalar c * (multiplicationMatrix B z) ^ b =
      multiplicationMatrix B (Units.map (algebraMap F K).toMonoidHom c * z ^ b) := by
  have hscalar : multiplicationMatrix B (Units.map (algebraMap F K).toMonoidHom c) =
      (GeneralLinear.scalar c : GeneralLinear n F) := by
    apply Units.ext
    exact (Algebra.leftMulMatrix B).commutes (c : F)
  change GeneralLinear.scalar c * (multiplicationMatrix B z) ^ b =
    Units.map (Algebra.leftMulMatrix B).toMonoidHom
      (Units.map (algebraMap F K).toMonoidHom c * z ^ b)
  rw [map_mul, map_pow]
  exact congrArg (· * (multiplicationMatrix B z) ^ b) hscalar.symm

private theorem multiplicationMatrix_mem_compactSlopeSet (B : Module.Basis (Fin n) F K)
    (z : Kˣ) (c : Fˣ) (b : ℕ)
    (hz : IsIntegral (valuation F).integer
      ((Units.map (algebraMap F K).toMonoidHom c * z ^ b : Kˣ) : K))
    (hzinv : IsIntegral (valuation F).integer
      (↑((Units.map (algebraMap F K).toMonoidHom c * z ^ b : Kˣ)⁻¹) : K)) :
    multiplicationMatrix B z ∈ compactSlopeSet n c b := by
  change HasUnitRoots (GeneralLinear.scalar c * (multiplicationMatrix B z) ^ b).val.charpoly
  rw [scalar_mul_pow_multiplicationMatrix B c z b]
  exact hasUnitRoots_multiplicationMatrix_of_integral B _ hz hzinv

end IntegralMultiplication

private local instance {p : ℕ} [Fact p.Prime] (F : PadicField p) :
    TopologicalSpace F.Carrier := F.canonicalTopologicalData.topology
private local instance {p : ℕ} [Fact p.Prime] (F : PadicField p) :
    ValuativeRel F.Carrier := F.canonicalTopologicalData.valuativeRel
private local instance {p : ℕ} [Fact p.Prime] (F : PadicField p) :
    IsNonarchimedeanLocalField F.Carrier := F.canonicalTopologicalData.localField

/-- In multiplication coordinates, making the rescaled power a unit of the
upper integer ring puts the matrix on the indicated compact slope. -/
def MultiplicationMatrixSlopeStatement : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (F : PadicField.{u} p) (K : PadicField.{v} p)
    [Algebra F.Carrier K.Carrier] [IsScalarTower (Padic p) F.Carrier K.Carrier]
    {n : ℕ} (B : Module.Basis (Fin n) F.Carrier K.Carrier)
    (z : K.Carrierˣ) (c : F.Carrierˣ) (b : ℕ),
    K.canonicalTopologicalData.ord (algebraMap F.Carrier K.Carrier (c : F.Carrier)) +
      (b : ℤ) * K.canonicalTopologicalData.ord (z : K.Carrier) = 0 →
    multiplicationMatrix B z ∈ compactSlopeSet n c b

set_option maxHeartbeats 800000 in
theorem multiplicationMatrixSlope : MultiplicationMatrixSlopeStatement.{u,v} := by
  intro p _ F K _ _ n B z c b h
  let w := Units.map (algebraMap F.Carrier K.Carrier).toMonoidHom c * z ^ b
  let T := K.canonicalTopologicalData
  have hord : T.ord (w : K.Carrier) = 0 := by
    change T.ord (algebraMap F.Carrier K.Carrier (c : F.Carrier) * (z : K.Carrier) ^ b) = 0
    rw [T.ord_mul ((map_ne_zero (algebraMap F.Carrier K.Carrier)).mpr c.ne_zero)
      (pow_ne_zero _ z.ne_zero)]
    rw [← zpow_natCast]
    exact (congrArg (fun k : ℤ => T.ord (algebraMap F.Carrier K.Carrier (c : F.Carrier)) + k)
      (T.ord_zpow (z : K.Carrier) (b : ℤ))).trans h
  have hw : valuation K.Carrier (w : K.Carrier) = 1 :=
    (ord_eq_zero_iff_valuation_eq_one w).mp hord
  have hwinv : valuation K.Carrier (↑(w⁻¹) : K.Carrier) = 1 := by
    rw [Units.val_inv_eq_inv_val, map_inv₀, hw, inv_one]
  have hint (x : K.Carrier) (hx : valuation K.Carrier x = 1) :
      IsIntegral (valuation F.Carrier).integer x :=
    ((padicSubfieldIntegerEquiv F K).symm
      ⟨x, (Valuation.mem_integer_iff _ _).mpr hx.le⟩).property
  exact multiplicationMatrix_mem_compactSlopeSet B z c b
    (hint (w : K.Carrier) hw) (hint (↑(w⁻¹) : K.Carrier) hwinv)

end Langlands.BaseChange
