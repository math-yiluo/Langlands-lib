import Langlands.Covering.KazhdanPatterson.KPSphericalCartan
import Langlands.Covering.KazhdanPatterson.KPSphericalModelRealization
import Langlands.LocalField.NormalizationConsumer
import Mathlib.LinearAlgebra.Basis.Basic

/-! # Diagonal representatives and the normalized spherical Cartan basis -/

noncomputable section

namespace Langlands.KazhdanPatterson

open GeneralLinear GeneralLinear.Iwasawa Conductor Multiplicative Module
open NormalizedTwoCocycle.Extension (projection sectionMap)

attribute [local instance] trivialCoefficientAction

variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {r m : ℕ} {ϖ : Fˣ}

local notation "v" => ValuativeRel.valuation F
local notation "absF" => LocalField.residueNormalizedAbsoluteValue F

/-- Diagonal coordinates of an integral exponent tuple. -/
def uniformizerDiagonal (ϖ : Fˣ) (b : Fin r → ℤ) : Fin r → Fˣ :=
  fun i => ϖ ^ b i

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
theorem integralSubgroup_eq_entrywise (O : Subring F) :
    integralSubgroup O m = GeneralLinearGroup.integralSubgroup (Fin (m + 1)) O := by
  ext g
  rw [Conductor.mem_integralSubgroup, GeneralLinearGroup.mem_integralSubgroup]

omit [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
theorem exists_uniformizerDiagonal_mul (hϖ : IsUniformizingElement v ϖ) (a : Fin r → Fˣ) :
    ∃ b : Fin r → ℤ, ∃ u : Fin r → Fˣ,
      (∀ i, u i ∈ FML.unitGroup F) ∧ a = uniformizerDiagonal ϖ b * u := by
  choose b u hu he using fun i => exists_zpow_mul_unit hϖ (a i)
  exact ⟨b, u, fun i => (Valuation.mem_unitGroup_iff F v (u i)).2 (hu i), funext he⟩

theorem kpDiagonalHalfModulus_ne_zero (a : Fin r → Fˣ) :
    (kpDiagonalHalfModulus F a : ℂ) ≠ 0 := by
  have hpos : 0 < kpDiagonalHalfModulus F a := by
    unfold kpDiagonalHalfModulus
    refine Finset.prod_pos fun i _ => Finset.prod_pos fun j _ => ?_
    split_ifs
    · exact Real.sqrt_pos.2 ((absF).pos_iff.2 (div_ne_zero (a i).ne_zero (a j).ne_zero))
    · exact zero_lt_one
  exact_mod_cast hpos.ne'

/-- Scaling all coordinates and multiplying by integral units preserves the half modulus,
also after taking coordinatewise powers. -/
theorem kpDiagonalHalfModulus_mul_scalar_units_pow (a u : Fin r → Fˣ) (s : Fˣ) (n : ℕ)
    (hu : ∀ i, u i ∈ FML.unitGroup F) :
    kpDiagonalHalfModulus F ((a * (fun _ => s) * u) ^ n) =
      kpDiagonalHalfModulus F (a ^ n) := by
  unfold kpDiagonalHalfModulus
  refine Finset.prod_congr rfl fun i _ => Finset.prod_congr rfl fun j _ => ?_
  split_ifs
  · congr 1
    simp only [Pi.pow_apply, Pi.mul_apply, Units.val_pow_eq_pow_val, Units.val_mul,
      map_div₀, map_pow, map_mul, LocalField.residueNormalizedAbsoluteValue_unit F _ (hu i),
      LocalField.residueNormalizedAbsoluteValue_unit F _ (hu j), mul_pow, one_pow, mul_one]
    exact mul_div_mul_right _ _ (pow_ne_zero _ ((absF).pos_iff.2 s.ne_zero).ne')
  · rfl

/-- A dominant diagonal consists of normalized antitone uniformizer powers, a common
scalar power, and an integral diagonal. -/
theorem exists_normalized_uniformizerDiagonal_mul (hϖ : IsUniformizingElement v ϖ)
    (hord : FML.ord F (ϖ : F) = 1) {a : Fin (m + 1) → Fˣ}
    (ha : Monotone fun i => absF (a i : F)) :
    ∃ b : SphericalDominantExponents m, ∃ l : ℤ, ∃ u : Fin (m + 1) → Fˣ,
      (∀ i, u i ∈ FML.unitGroup F) ∧
      a = uniformizerDiagonal ϖ b.val * (fun _ => ϖ ^ l) * u := by
  obtain ⟨b, u, hu, he⟩ := exists_uniformizerDiagonal_mul hϖ a
  have hab (i : Fin (m + 1)) : absF (a i : F) = (LocalField.residueCardinality F : ℝ) ^ (-b i) := by
    rw [congrFun he i]
    simp only [uniformizerDiagonal, Pi.mul_apply, Units.val_mul, Units.val_zpow_eq_zpow_val,
      map_mul, LocalField.residueNormalizedAbsoluteValue_unit F _ (hu i), mul_one,
      LocalField.residueNormalizedAbsoluteValue_zpow_of_ord_one F hord]
  have hb : Antitone b := by
    intro i j hij
    have habs := ha hij
    change absF (a i : F) ≤ absF (a j : F) at habs
    rw [hab i, hab j] at habs
    have hq : 1 < (LocalField.residueCardinality F : ℝ) := by
      exact_mod_cast LocalField.residueCardinality_gt_one F
    exact neg_le_neg_iff.mp ((zpow_le_zpow_iff_right₀ hq).1 habs)
  let l := b (Fin.last m)
  let d : Fin (m + 1) → ℤ := fun i => b i - l
  refine ⟨⟨d, fun i j hij => sub_le_sub_right (hb hij) l, sub_self l⟩, l, u, hu, ?_⟩
  rw [he]
  funext i
  change ϖ ^ b i * u i = (ϖ ^ (b i - l) * ϖ ^ l) * u i
  rw [← zpow_add, sub_add_cancel]

namespace CoverSphericalModel

variable {E C : Type*} [Group E] [Group C]
variable (M : Langlands.KazhdanPatterson.CoverSphericalModel (ValuativeRel.valuation F) m E C)

/-- The Cartan function with half-modulus value on the normalized lattice representative. -/
def normalizedCartanFunction (b : SphericalDominantExponents m) : E → ℂ :=
  M.sphericalCartanFunction
    (fun d => kpDiagonalHalfModulus F ((uniformizerDiagonal M.ϖ d.val) ^ M.n)) b

theorem isSphericalCosetFunction_normalizedCartanFunction (b : SphericalDominantExponents m) :
    IsSphericalCosetFunction M.κ.range M.ζ M.χ (M.t (ofAdd b.val))
      (kpDiagonalHalfModulus F ((uniformizerDiagonal M.ϖ b.val) ^ M.n))
      (M.normalizedCartanFunction b) :=
  M.isSphericalCosetFunction_sphericalCartanFunction _ b

/-- The half-modulus-normalized basis of the spherical Hecke subspace. -/
def normalizedCartanBasis :
    Basis (SphericalDominantExponents m) ℂ (sphericalHeckeSubmodule M.κ.range M.ζ M.χ) := by
  let a : SphericalDominantExponents m → ℂ :=
    fun b => kpDiagonalHalfModulus F ((uniformizerDiagonal M.ϖ b.val) ^ M.n)
  have ha (b) : a b ≠ 0 := kpDiagonalHalfModulus_ne_zero _
  exact (Basis.span (M.linearIndependent_sphericalCartanFunction a ha)).map
    (LinearEquiv.ofEq _ _ (M.span_sphericalCartanFunction a ha))

theorem normalizedCartanBasis_apply (b : SphericalDominantExponents m) :
    (M.normalizedCartanBasis b : E → ℂ) = M.normalizedCartanFunction b := by
  rw [normalizedCartanBasis, Basis.map_apply, LinearEquiv.coe_ofEq_apply, Basis.coe_span_apply]
  rfl

variable (L : (Fin (m + 1) → Fˣ) →* E)
variable (hL : ∀ b : Fin (m + 1) → ℤ, L (uniformizerDiagonal M.ϖ b) = M.t (ofAdd b))
variable (hunit : ∀ u : Fin (m + 1) → Fˣ, (∀ i, u i ∈ FML.unitGroup F) →
  L u ∈ (M.κ.range : Subgroup E))

include hL hunit in
/-- The prescribed spherical function exists at every diagonal representative. -/
theorem sphericalCosetFunction_exists_diagonal (a : Fin (m + 1) → Fˣ) :
    ∃ φ : E → ℂ, IsSphericalCosetFunction (M.κ.range : Subgroup E) (M.ζ : C →* E) M.χ (L a)
      (kpDiagonalHalfModulus F (a ^ M.n)) φ := by
  obtain ⟨b, u, hu, ha⟩ := exists_uniformizerDiagonal_mul M.hϖ a
  obtain ⟨k, hk⟩ := hunit u hu
  have hx : L a = M.t (ofAdd b) * M.κ k := by rw [ha, map_mul, hL, hk]
  obtain ⟨φ, hφ⟩ := M.sphericalCosetFunction_exists_t (ofAdd b)
    (kpDiagonalHalfModulus F (a ^ M.n))
  have hcell : L a ∈ sphericalCell M.κ.range M.ζ (M.t (ofAdd b)) :=
    ⟨1, one_mem _, M.κ k, ⟨k, rfl⟩, 1, by simpa only [map_one, one_mul, mul_one] using hx⟩
  have hv : φ (L a) = (kpDiagonalHalfModulus F (a ^ M.n) : ℂ) := by
    rw [hx]
    simpa only [map_one, one_mul, mul_one, inv_one, Units.val_one] using
      hφ.1 1 (one_mem _) (M.κ k) ⟨k, rfl⟩ 1
  exact ⟨φ, hv ▸ hφ.of_mem M.κ.range M.χ M.commute_ζ hcell⟩

include hL hunit in
/-- Changing a normalized Cartan representative by a scalar power and integral units
multiplies the prescribed basis function by the character of that scalar power. -/
theorem sphericalCosetFunction_eq_smul_normalizedCartanFunction
    {a : Fin (m + 1) → Fˣ} (b : SphericalDominantExponents m) (l : ℤ) {u : Fin (m + 1) → Fˣ}
    (hu : ∀ i, u i ∈ FML.unitGroup F)
    (ha : a = uniformizerDiagonal M.ϖ b.val * (fun _ => M.ϖ ^ l) * u)
    {φ : E → ℂ}
    (hφ : IsSphericalCosetFunction (M.κ.range : Subgroup E) (M.ζ : C →* E) M.χ (L a)
      (kpDiagonalHalfModulus F (a ^ M.n)) φ) :
    φ = (M.χ (M.tC ^ l) : ℂ) • M.normalizedCartanFunction b := by
  let c := M.tC ^ l
  obtain ⟨k, hk⟩ := hunit u hu
  have hx : L a = M.t (ofAdd b.val) * M.ζ c * M.κ k := by
    have hc : L (fun _ => M.ϖ ^ l) = M.ζ c := by
      rw [show (fun _ : Fin (m + 1) => M.ϖ ^ l) =
        uniformizerDiagonal M.ϖ (fun _ => l) from rfl, hL]
      simpa only [zero_add, ofAdd_zero, map_one, one_mul] using M.t_add_const 0 l
    rw [ha, map_mul, map_mul, hL, hc, hk]
  have hcell : L a ∈ sphericalCell M.κ.range M.ζ (M.t (ofAdd b.val)) :=
    ⟨1, one_mem _, M.κ k, ⟨k, rfl⟩, c, by simpa only [one_mul] using hx⟩
  have hb := M.isSphericalCosetFunction_normalizedCartanFunction b
  let f := M.normalizedCartanFunction b
  change IsSphericalCosetFunction M.κ.range M.ζ M.χ (M.t (ofAdd b.val)) _ f at hb
  have hf : f (L a) = (kpDiagonalHalfModulus F (a ^ M.n) : ℂ) * ((M.χ c)⁻¹ : ℂˣ) := by
    rw [hx, ha, kpDiagonalHalfModulus_mul_scalar_units_pow _ _ _ _ hu]
    simpa only [one_mul] using hb.1 1 (one_mem _) (M.κ k) ⟨k, rfl⟩ c
  have hval : ((M.χ c : ℂ) • f) (L a) = (kpDiagonalHalfModulus F (a ^ M.n) : ℂ) := by
    rw [Pi.smul_apply, smul_eq_mul, hf, mul_left_comm, ← Units.val_mul, mul_inv_cancel,
      Units.val_one, mul_one]
  apply sphericalCosetFunction_unique M.κ.range M.χ hφ
  rw [← hval]
  exact (hb.smul M.κ.range M.χ (M.χ c : ℂ)).of_mem M.κ.range M.χ M.commute_ζ hcell

end CoverSphericalModel

section Power

variable {n : ℕ} {σ : CentralTwoCocycle (GeneralLinear (m + 1) F) (rootsOfUnity n F)}
  {D : LocalSplitData (projection σ)} {hn : (n : F) ≠ 0}
  (hD : IsKPNormalizedIntegralSplitData σ D hn)
  (H : Fˣ →* Fˣ →* rootsOfUnity n F) (c : ℤ)
  (hA : ∀ a : rootsOfUnity n F, a ^ n = 1)
  (hσ : ∀ a b : Fin (m + 1) → Fˣ, σ (diagonalUnits a, diagonalUnits b) = torusPairing H c a b)

/-- The diagonal power section viewed as a homomorphism to the whole cover. -/
def kpSphericalDiagonalLift : (Fin (m + 1) → Fˣ) →* σ.Extension :=
  (leviPreimage (BlockShape.singletons (m + 1)) σ).subtype.comp
    ((Subgroup.center (leviPreimage (BlockShape.singletons (m + 1)) σ)).subtype.comp
      (kpTorusPowerSection σ H c n hA hσ))

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
theorem kpSphericalDiagonalLift_apply (a : Fin (m + 1) → Fˣ) :
    kpSphericalDiagonalLift H c hA hσ a = sectionMap σ (diagonalUnits (a ^ n)) :=
  rfl

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
theorem kpSphericalDiagonalLift_uniformizer (b : Fin (m + 1) → ℤ) :
    kpSphericalDiagonalLift H c hA hσ (uniformizerDiagonal ϖ b) =
      kpSphericalTorus H c hA hσ ϖ (ofAdd b) :=
  rfl

include hD in
theorem kpSphericalDiagonalLift_mem_range {a : Fin (m + 1) → Fˣ}
    (ha : ∀ i, a i ∈ FML.unitGroup F) :
    kpSphericalDiagonalLift H c hA hσ a ∈ (kpSphericalIntegralLift hD).range := by
  have hmem : diagonalUnits (a ^ n) ∈ integralSubgroup (FML.ringOfIntegers F) m := by
    rw [integralSubgroup_eq_entrywise]
    refine (diagonalUnits_mem_integralSubgroup_iff (a ^ n)).2 fun i => ?_
    exact pow_mem (ha i) _
  exact ⟨⟨_, hmem⟩, kpSphericalIntegralLift_diagonal hD _ hmem⟩

include hD in
/-- Pulling the covered central character back along scalar powers gives an unramified
character of the linear scalars. -/
theorem kpSphericalLinearCharacter_unramified
    (χt : Subgroup.center σ.Extension →* ℂˣ) (χ : Fˣ →* ℂˣ)
    (hunr : ∀ z : Subgroup.center σ.Extension, z.val ∈ D.lift.range → χt z = 1)
    (hχ : ∀ z, χt ⟨scalarPowerLift σ n z, scalarPowerLift_mem_center σ n hA z⟩ = χ z)
    (a : Fˣ) (ha : scalar a ∈ integralSubgroup (FML.ringOfIntegers F) m) : χ a = 1 := by
  rw [← hχ]
  apply hunr
  have hp : scalar (a ^ n) ∈ integralSubgroup (FML.ringOfIntegers F) m := by
    rw [map_pow]
    exact pow_mem ha _
  have he := diagonalUnits_const_eq_scalar (r := m + 1) (a ^ n)
  have hmem : diagonalUnits (fun _ : Fin (m + 1) => a ^ n) ∈
      integralSubgroup (FML.ringOfIntegers F) m := he.symm ▸ hp
  rw [← range_kpSphericalIntegralLift hD]
  refine ⟨⟨_, hmem⟩, ?_⟩
  change kpSphericalIntegralLift hD ⟨_, hmem⟩ = sectionMap σ (scalar (a ^ n))
  rw [← he]
  exact kpSphericalIntegralLift_diagonal hD _ hmem

end Power

end Langlands.KazhdanPatterson
