import Langlands.Covering.KazhdanPatterson.GenuineMetaplecticTensorProduct
import Langlands.Covering.KazhdanPatterson.KPSegmentBlockScalar
import Langlands.Covering.KazhdanPatterson.SteinbergPushout
import Langlands.LocalField.ResidueNormalization
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! # The central modulus of a metaplectic tensor product -/

noncomputable section

open CategoryTheory
open scoped BigOperators

namespace Langlands.KazhdanPatterson

open GeneralLinear (BlockShape determinant scalar)
open NormalizedTwoCocycle.Extension (projection projection_surjective)

universe uF uA uV uG

attribute [local instance] trivialCoefficientAction

private theorem mem_center_of_projection_eq_scalar_power
    {F : Type uF} [Field F] {A : Type uA} [CommGroup A] {r e : ℕ}
    (γ : CentralTwoCocycle (GeneralLinear r F) A) (hexp : ∀ a : A, a ^ e = 1)
    (a : Fˣ) (x : (γ).Extension) (hx : projection γ x = scalar (a ^ e)) :
    x ∈ Subgroup.center (γ).Extension := by
  have hc := coverScalarPower_mem_center γ e hexp a
  have hker : x * (coverScalarPower γ e a)⁻¹ ∈ (projection γ).ker := by
    rw [MonoidHom.mem_ker, map_mul, map_inv, hx, projection_coverScalarPower, mul_inv_cancel]
  have hmul := (Subgroup.center (γ).Extension).mul_mem ((γ).ker_projection_le_center hker) hc
  rwa [inv_mul_cancel_right] at hmul

private theorem external_action_of_scalar {k : ℕ} {Γ : Fin k → Type uG} [∀ i, Group (Γ i)]
    {V : Fin k → Type uV} [∀ i, AddCommGroup (V i)] [∀ i, Module ℂ (V i)]
    (ρ : ∀ i, Representation ℂ (Γ i) (V i)) (x : ∀ i, Γ i) (lam : Fin k → ℂ)
    (h : ∀ i v, ρ i (x i) v = lam i • v) (v : PiTensorProduct ℂ V) :
    FiniteTensor.external ρ x v = (∏ i, lam i) • v := by
  induction v using PiTensorProduct.induction_on with
  | smul_tprod b v =>
    simp only [map_smul, FiniteTensor.external_tprod]
    rw [show (fun i => ρ i (x i) (v i)) = (fun i => lam i • v i) from funext (fun i => h i (v i)),
      MultilinearMap.map_smul_univ, smul_comm b (∏ i, lam i)]
  | add v w hv hw => simp only [map_add, hv, hw, smul_add]

variable {F : Type uF} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {A : Type uA} [CommGroup A] {r : ℕ}
  (B : BlockShape r) (e : ℕ) (σ : CentralTwoCocycle (GeneralLinear r F) A)
  (he : (e : F) ≠ 0) (D : LocalSplitData (projection σ)) (ε : FaithfulCoefficientCharacter A)
  (κ : ∀ i : Fin B.length, CentralTwoCocycle (GeneralLinear (B.size i) F) A)
  (H : Fˣ →* Fˣ →* A) (c : ℤ)
  (m : NormalizedTwoCocycle.MapData (blockLeviCocycle B κ H c) σ
    (MonoidHom.id A) (B.leviEmbedding F)) (hexp : ∀ a : A, a ^ e = 1)
  (Dᵢ : ∀ i : Fin B.length, LocalSplitData (projection (twistedBlockCocycle B κ H c i)))
  (hB : 0 < B.length)

set_option quotPrecheck false

local notation "γ" => twistedBlockCocycle B κ H c

/-- The central character of every block has modulus `|det|^(s i)`, where the
determinant is taken after projection to the linear group and `|·|` is the
normalized absolute value of the local field. -/
def HasBlockCentralNormExponents
    (χ : ∀ i, Subgroup.center ((twistedBlockCocycle B κ H c) i).Extension →* ℂˣ)
    (s : Fin B.length → ℝ) : Prop :=
  ∀ i (z : Subgroup.center ((twistedBlockCocycle B κ H c) i).Extension),
    ‖(χ i z : ℂ)‖ = LocalField.residueNormalizedAbsoluteValue F
      (determinant (projection ((twistedBlockCocycle B κ H c) i) z) : F) ^ s i

variable
  {π : ∀ i : Fin B.length,
    letI : TopologicalSpace ((twistedBlockCocycle B κ H c) i).Extension := (Dᵢ i).topology
    GenuineSmoothRep.{uA, max uF uA, uV} (NormalizedTwoCocycle.Extension.inl ((twistedBlockCocycle B κ H c) i)) ε}
  {ω : Subgroup.center σ.Extension →* ℂˣ}
  {τ : letI : TopologicalSpace σ.Extension := D.topology
    GenuineSmoothRep.{uA, max uF uA, uV} (leviPreimageCoefficientInclusion B σ) ε}
  (hτ : IsGenuineMetaplecticTensorProduct B e σ he D ε κ H c m hexp Dᵢ hB π ω τ)
  (χ : ∀ i, Subgroup.center ((twistedBlockCocycle B κ H c) i).Extension →* ℂˣ)
  (hχ : ∀ i, letI : TopologicalSpace ((twistedBlockCocycle B κ H c) i).Extension := (Dᵢ i).topology
    (π i).obj.HasCentralCharacter (χ i))
  (s : Fin B.length → ℝ)
  (hNorm : HasBlockCentralNormExponents B κ H c χ s)

set_option maxHeartbeats 1500000 in
include hτ hχ hNorm in
/-- On a central lift of a scalar, the modulus of the ambient tensor character
is the scalar norm raised to the block-size-weighted sum of the factor exponents. -/
theorem IsGenuineMetaplecticTensorProduct.norm_character_eq_scalarPower
    (z : Subgroup.center σ.Extension) (a : Fˣ) (hz : projection σ z = scalar a) :
    ‖(ω z : ℂ)‖ =
      LocalField.residueNormalizedAbsoluteValue F (a : F) ^ (∑ i, (B.size i : ℝ) * s i) := by
  let : TopologicalSpace σ.Extension := D.topology
  let : ∀ i, TopologicalSpace (γ i).Extension := fun i => (Dᵢ i).topology
  let : ∀ i, TopologicalSpace (powerFactorPreimage B e κ H c i) :=
    fun i => powerFactorPreimageTopology B e κ H c i (Dᵢ i)
  let W : BlockPowerLevi B e F := fun i =>
    ⟨scalar (a ^ e), (mem_determinantPowerSubgroup e (B.size i) _).mpr
      ⟨a ^ B.size i, by
        rw [Matrix.GeneralLinearGroup.det_scalar, Fintype.card_fin, ← pow_mul, ← pow_mul,
          Nat.mul_comm e]⟩⟩
  have hproj : projection σ ((z : σ.Extension) ^ e) = scalar (a ^ e) := by
    rw [map_pow, hz, map_pow]
  have hpow : (z : σ.Extension) ^ e ∈ powerLeviPreimage B e σ :=
    ⟨W, (B.leviEmbedding_diagonalScalar F (a ^ e)).trans hproj.symm⟩
  let p := localAmbientPowerPresentation B e κ H c σ m hexp hB
  let zPow : powerLeviPreimage B e σ := ⟨(z : σ.Extension) ^ e, hpow⟩
  obtain ⟨x, hx⟩ := p.surjective zPow
  have hBlock : ∀ i, projection (γ i) (x i).val = scalar (a ^ e) := by
    have h := congrArg (fun y : powerLeviPreimage B e σ => y.val.right) hx
    change B.leviEmbedding F (fun i => (x i).val.right) =
      projection σ ((z : σ.Extension) ^ e) at h
    rw [hproj, ← B.leviEmbedding_diagonalScalar F (a ^ e)] at h
    exact fun i => congrFun (B.leviEmbedding_injective F h) i
  let zᵢ (i : Fin B.length) : Subgroup.center (γ i).Extension :=
    ⟨(x i).val, mem_center_of_projection_eq_scalar_power (γ i) hexp a _ (hBlock i)⟩
  let C (i : Fin B.length) : ℂ := χ i (zᵢ i)
  let V := fun i => (blockPowerRestriction B e ε κ H c Dᵢ i).obj (π i)
  let T := coveredLeviBlockPowerTensor B e σ he D ε κ H c m hexp Dᵢ hB π
  have hAct (w : T.obj) :
      T.obj.representation (coveredLeviPowerEquiv B e σ zPow) w = (∏ i, C i) • w := by
    rw [← hx]
    change (coveredLeviPowerTensor B e σ he D ε κ H c m hexp Dᵢ hB V).obj.representation
      (coveredLeviPowerEquiv B e σ (p.projection x)) w = _
    rw [coveredLeviPowerTensor_projection B e σ he D ε κ H c m hexp Dᵢ hB V x]
    exact external_action_of_scalar (fun i => (V i).obj.representation) x C
      (fun i v => hχ i (zᵢ i) v) w
  obtain ⟨_, hω, f, v, hv⟩ := hτ
  have hωpow : (ω (z ^ e) : ℂ) = ∏ i, C i := by
    let w : τ.obj := SmoothRep.hom f v
    have hw : w ≠ 0 := hv
    have h := (SmoothRep.hom f).isIntertwining _ _ (coveredLeviPowerEquiv B e σ zPow) v
    rw [hAct v, map_smul] at h
    change (∏ i, C i) • w =
      τ.obj.representation
        (⟨((z ^ e : Subgroup.center σ.Extension) : σ.Extension),
          center_le_leviPreimage B σ (z ^ e).property⟩ : leviPreimage B σ) w at h
    exact (smul_left_injective ℂ hw (h.trans (hω (z ^ e) w))).symm
  let b := LocalField.residueNormalizedAbsoluteValue F ((a ^ e : Fˣ) : F)
  have hb : 0 < b :=
    (LocalField.residueNormalizedAbsoluteValue F).pos_iff.mpr (Units.ne_zero _)
  have hCi (i : Fin B.length) : ‖C i‖ = b ^ ((B.size i : ℝ) * s i) := by
    change ‖(χ i (zᵢ i) : ℂ)‖ = _
    rw [hNorm i]
    change LocalField.residueNormalizedAbsoluteValue F
      (determinant (projection (γ i) (x i).val) : F) ^ s i = _
    rw [hBlock i, Matrix.GeneralLinearGroup.det_scalar, Fintype.card_fin,
      Units.val_pow_eq_pow_val, AbsoluteValue.map_pow]
    change (b ^ B.size i) ^ s i = _
    rw [Real.rpow_mul hb.le, Real.rpow_natCast]
  let y := LocalField.residueNormalizedAbsoluteValue F (a : F)
  have hy : 0 ≤ y := (LocalField.residueNormalizedAbsoluteValue F).nonneg _
  have hby : b = y ^ e := by
    simp only [b, y, Units.val_pow_eq_pow_val, AbsoluteValue.map_pow]
  have he₀ : e ≠ 0 := by rintro rfl; exact he (by simp)
  apply (pow_left_inj₀ (norm_nonneg _) (Real.rpow_nonneg hy _) he₀).mp
  rw [← norm_pow, ← Units.val_pow_eq_pow_val, ← map_pow, hωpow, norm_prod]
  simp_rw [hCi]
  rw [← Real.rpow_sum_of_pos hb, hby]
  exact (Real.rpow_pow_comm hy _ e).symm

include hτ hχ hNorm in
/-- A zero block-size-weighted exponent sum gives unitary modulus on the entire
ambient center, for every realization of the metaplectic tensor product. -/
theorem IsGenuineMetaplecticTensorProduct.norm_character_eq_one_of_weighted_sum_eq_zero
    (hs : ∑ i, (B.size i : ℝ) * s i = 0) (z : Subgroup.center σ.Extension) :
    ‖(ω z : ℂ)‖ = 1 := by
  have hproj : projection σ z ∈ Subgroup.center (GeneralLinear r F) :=
    Subgroup.map_center_le_center (projection_surjective σ) ⟨z, z.property, rfl⟩
  rw [Matrix.GeneralLinearGroup.center_eq_range_scalar] at hproj
  obtain ⟨a, ha⟩ := hproj
  rw [hτ.norm_character_eq_scalarPower B e σ he D ε κ H c m hexp Dᵢ hB
    χ hχ s hNorm z a ha.symm, hs, Real.rpow_zero]

end Langlands.KazhdanPatterson
