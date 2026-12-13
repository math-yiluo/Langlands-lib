import Langlands.Covering.KazhdanPatterson.KPSphericalShellCriterion

/-! # Symmetries of translated spherical averages -/

noncomputable section

namespace Langlands.KazhdanPatterson.CoverSphericalModel

open GeneralLinear GeneralLinear.PositiveSpherical GeneralLinear.IntegralReduction
  GeneralLinear.Iwasawa GeneralLinear.TorusConjugateIntegral Conductor Multiplicative

variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {m : ℕ} {E C : Type*} [Group E] [Group C]
  (M : CoverSphericalModel (ValuativeRel.valuation F) m E C)
  (b : SphericalDominantExponents m)
  (U : Subgroup (integralSubgroup (ValuativeRel.valuation F).integer m)) [U.FiniteIndex]
  (z : Multiplicative (Fin (m+1) → ℤ) →* ℂˣ) (hz : z (ofAdd 1) = M.χ M.tC)

local notation "v" => ValuativeRel.valuation F
local notation "K" => integralSubgroup (Valuation.integer (ValuativeRel.valuation F)) m
local notation "P" => MonoidHom.ker (reduction (Valuation.integer (ValuativeRel.valuation F)) m)
local notation "ω" => z * latticeModulus M
local notation "t" => M.t (ofAdd b.val)

/-- The summand of the translated average, evaluated at an integral element. -/
def translatedValue (g : E) (k : K) : ℂ :=
  M.sphericalVector ω (g * (M.κ k * t)) / M.cartanFactor b

include hz

lemma translatedValue_eq (g : E) (k l : K) (hkl : k⁻¹ * l ∈ M.cartanStabilizer b) :
    M.translatedValue b z g k = M.translatedValue b z g l := by
  have ha : Antitone (M.n • toAdd (ofAdd b.val)) := fun i j hij =>
    nsmul_le_nsmul_right (b.property.1 hij) _
  let a : conjIntegral v M.ϖ (M.n • toAdd (ofAdd b.val)) := ⟨(k⁻¹ * l).val, hkl⟩
  have he := M.t_inv_mul_κ_mul_t_of_antitone (ofAdd b.val) ha a
  change (t)⁻¹ * M.κ (k⁻¹ * l) * t = _ at he
  unfold translatedValue
  rw [← (M.isSemiSpherical_sphericalVector ω (M.mul_modulus_scalar z hz)).mul_κ
    (g * (M.κ k * t)) (conjIntegralConj M.ϖ _ a), ← he, map_mul, map_inv]
  congr 2
  group

lemma translatedAverage_nU (k : K) (g : E) (u : upperUnipotent (m+1) F) :
    M.translatedAverage b U z k (M.nU u * g) = M.translatedAverage b U z k g := by
  unfold translatedAverage
  apply sphericalFiniteAverage.congr
  intro p _
  rw [mul_assoc, (M.isSemiSpherical_sphericalVector ω (M.mul_modulus_scalar z hz)).nU_mul]

lemma translatedAverage_diag (k : K) (g : E) (d : Fin (m+1) → Fˣ) (hd : diagonalUnits d ∈ K) :
    M.translatedAverage b U z k (M.κ ⟨_, hd⟩ * g) = M.translatedAverage b U z k g := by
  unfold translatedAverage
  apply sphericalFiniteAverage.congr
  intro p _
  rw [mul_assoc, (M.isSemiSpherical_sphericalVector ω (M.mul_modulus_scalar z hz)).diag_mul]

lemma translatedAverage_ζ (k : K) (g : E) (c : C) :
    M.translatedAverage b U z k (M.ζ c * g) = (M.χ c : ℂ) * M.translatedAverage b U z k g := by
  unfold translatedAverage
  rw [← smul_eq_mul (M.χ c : ℂ), ← map_smul]
  apply sphericalFiniteAverage.congr
  intro p _
  rw [mul_assoc, (M.isSemiSpherical_sphericalVector ω (M.mul_modulus_scalar z hz)).ζ_mul,
    Pi.smul_apply, smul_eq_mul, mul_div_assoc]

lemma translatedAverage_t (k : K) (g : E) (a : Multiplicative (Fin (m+1) → ℤ)) :
    M.translatedAverage b U z k (M.t a * g) = ((ω) a : ℂ) * M.translatedAverage b U z k g := by
  unfold translatedAverage
  rw [← smul_eq_mul ((ω) a : ℂ), ← map_smul]
  apply sphericalFiniteAverage.congr
  intro p _
  rw [mul_assoc, M.sphericalVector_t_mul ω (M.mul_modulus_scalar z hz), Pi.smul_apply,
    smul_eq_mul, mul_div_assoc]

variable [hN : U.Normal] (hU : U ≤ M.cartanStabilizer b)
include hU

lemma translatedAverage_κ (k : K) (g : E) (a : K) :
    M.translatedAverage b U z k (g * M.κ a) = M.translatedAverage b U z (a * k) g := by
  have he (p r : K) (hp : p⁻¹ * r ∈ U) :
      M.translatedValue b z g (p * (a * k)) = M.translatedValue b z g (r * (a * k)) := by
    apply M.translatedValue_eq b z hz
    apply hU
    simpa [mul_assoc] using hN.conj_mem' _ hp (a * k)
  refine Eq.trans ?_ (sphericalFiniteAverage.conj P U (fun p => M.translatedValue b z g (p * (a * k))) he a⁻¹)
  apply sphericalFiniteAverage.congr
  intro p _
  simp only [translatedValue, inv_inv, mul_assoc, inv_mul_cancel_left, map_mul]

lemma translatedAverage_κ_of_stabilizer (k : K) (g : E) (a : K)
    (ha : k⁻¹ * a * k ∈ M.cartanStabilizer b) :
    M.translatedAverage b U z k (g * M.κ a) = M.translatedAverage b U z k g := by
  rw [M.translatedAverage_κ b U z hz hU]
  symm
  apply sphericalFiniteAverage.congr
  intro p _
  apply M.translatedValue_eq b z hz
  simpa [mul_assoc] using ha

lemma translatedAverage_κ_of_ker (k : K) (g : E) (a : K) (ha : a ∈ P) :
    M.translatedAverage b U z k (g * M.κ a) = M.translatedAverage b U z k g := by
  rw [M.translatedAverage_κ b U z hz hU]
  exact sphericalFiniteAverage.fiber P U (reduction (Valuation.integer v) m) rfl (M.translatedValue b z g)
    (fun p r hpr => M.translatedValue_eq b z hz g p r (hU hpr)) (k := a * k) (l := k)
    (by rw [map_mul, MonoidHom.mem_ker.mp ha, one_mul])

lemma translatedAverage_κ_diag (w : Equiv.Perm (Fin (m+1))) (g : E)
    (d : Fin (m+1) → Fˣ) (hd : diagonalUnits d ∈ K) :
    M.translatedAverage b U z (integralPerm v w) (g * M.κ ⟨_, hd⟩) =
      M.translatedAverage b U z (integralPerm v w) g := by
  apply M.translatedAverage_κ_of_stabilizer b U z hz hU
  apply M.lower_mem_cartanStabilizer
  have he : ((integralPerm v w)⁻¹ * (⟨_, hd⟩ : K) * integralPerm v w).val = diagonalUnits (d ∘ w) :=
    permutation_inv_conj_diagonalUnits w d
  intro i j hij
  rw [he, diagonalUnits_val, Matrix.diagonal_apply_ne _ hij.ne]

end Langlands.KazhdanPatterson.CoverSphericalModel
