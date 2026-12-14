import Langlands.Representation.Derivative.MirabolicDeterminant
import Langlands.Representation.NormalizedIntertwining.InversionIntegralCoordinates
import Langlands.Representation.NormalizedIntertwining.ShahidiBalancedJacquetStatement
import Langlands.Representation.Shahidi.IntertwiningPadic
import Langlands.Representation.Shahidi.OpenCellThreeBlock
import Langlands.Representation.Shahidi.UnramifiedOpenCellSection
import Langlands.Representation.Unramified.SphericalConstituentExistenceProof
import Langlands.Representation.Unramified.StandardHeckeSum

/-! # Spherical sections of the normalized two-block induction -/

noncomputable section

set_option autoImplicit false

namespace Langlands.Shahidi

open GeneralLinear NormalizedIntertwining
open scoped NNReal

universe uF uV

variable {p : ℕ} [Fact p.Prime] (F : PadicField.{uF} p)

local notation "T₀" => F.canonicalTopologicalData
private local instance : TopologicalSpace F.Carrier := F.canonicalTopologicalData.topology
private local instance (d : ℕ) : IsTopologicalGroup (GeneralLinear d F.Carrier) :=
  F.canonicalTopologicalData.generalLinearTopologicalGroup d

variable {m n : ℕ} {V₁ V₂ : Type uV} [AddCommGroup V₁] [Module ℂ V₁]
  [AddCommGroup V₂] [Module ℂ V₂]
  (π₁ : Representation ℂ (GeneralLinear (m + 1) F.Carrier) V₁)
  (π₂ : Representation ℂ (GeneralLinear (n + 1) F.Carrier) V₂)

local notation "hm" => Nat.succ_pos m
local notation "hn" => Nat.succ_pos n
local notation "B₀" => twoBlocks (m + 1) (n + 1) hm hn
local notation "K₀" => maximalCompact T₀ (m + 1 + (n + 1))
local notation "source" => PadicField.TopologicalData.ShahidiSourceSpace T₀ hm hn
local notation "eval" => PadicField.TopologicalData.shahidiSourceEval T₀ hm hn

private theorem inducingScalar_eq_one (s : ℂ) (q : (B₀).parabolic F.Carrier)
    (hq : q.val ∈ K₀) :
    sourceScalar (T₀).shahidiAbsoluteValue hm hn s ((B₀).leviProjection F.Carrier q) = 1 := by
  have h (i : Fin 2) :
      (T₀).shahidiAbsoluteValue ((B₀).leviProjection F.Carrier q i).val.det = 1 := by
    change (((T₀).determinantNorm _ ((B₀).leviProjection F.Carrier q i) : ℝ≥0) : ℝ) = 1
    rw [determinantNorm_eq_one_of_mem_integralSubgroup _
      (leviProjection_mem_integralSubgroup (T := T₀) q hq i)]
    rfl
  simp only [sourceScalar, h, Complex.ofReal_one, Complex.one_cpow, mul_one]

set_option maxHeartbeats 1600000 in
/-- A pure tensor of integral-compact fixed vectors extends to a right
integral-compact invariant section in the balanced two-block induction. -/
theorem exists_sphericalShahidiSource (s : ℂ) (v₁ : V₁) (v₂ : V₂)
    (h₁ : ∀ k ∈ maximalCompact T₀ (m + 1), π₁ k v₁ = v₁)
    (h₂ : ∀ k ∈ maximalCompact T₀ (n + 1), π₂ k v₂ = v₂) :
    ∃ f : source s π₁ π₂, eval s π₁ π₂ f 1 = pairTensor v₁ v₂ ∧
      ∀ g k, k ∈ K₀ → eval s π₁ π₂ f (g * k) = eval s π₁ π₂ f g := by
  let σ := (T₀).shahidiSourceInducing hm hn s π₁ π₂
  obtain ⟨f, hf, hfix⟩ :=
    Unramified.SphericalExistence.exists_fixed_smoothFunction ((B₀).parabolic F.Carrier) σ
      (maximalCompactOpen T₀) (fun g => by
        obtain ⟨q, hq, k, hk, hg⟩ := exists_parabolic_mul_maximalCompact T₀ B₀ g
        exact ⟨⟨q, hq⟩, k, hk, hg⟩) (pairTensor v₁ v₂) (by
          intro q hq
          rw [(T₀).isSourceCovariance_shahidiSource hm hn s π₁ π₂ q,
            inducingScalar_eq_one F s q hq, one_smul, blockTensor_pairTensor]
          rw [h₁ _ (leviProjection_mem_integralSubgroup (T := T₀) q hq 0),
            h₂ _ (leviProjection_mem_integralSubgroup (T := T₀) q hq 1)])
  refine ⟨f, hf, fun g k hk => ?_⟩
  rw [← (T₀).shahidiSource_apply, show (T₀).shahidiSource hm hn s π₁ π₂ k f = f from
    hfix ⟨k, hk⟩]

set_option maxHeartbeats 1000000 in
/-- The spherical section with a fixed identity value has a flat realization
over the balanced parameter line. -/
theorem exists_flat_sphericalShahidiSource (v₁ : V₁) (v₂ : V₂)
    (h₁ : ∀ k ∈ maximalCompact T₀ (m + 1), π₁ k v₁ = v₁)
    (h₂ : ∀ k ∈ maximalCompact T₀ (n + 1), π₂ k v₂ = v₂) :
    ∃ f : ∀ s : ℂ, source s π₁ π₂,
      (∀ s, eval s π₁ π₂ (f s) 1 = pairTensor v₁ v₂) ∧
      (∀ s g k, k ∈ K₀ → eval s π₁ π₂ (f s) (g * k) = eval s π₁ π₂ (f s) g) ∧
      IsFlatShahidiSourceFamily m n π₁ π₂ f := by
  choose f hf hfix using fun s => exists_sphericalShahidiSource F π₁ π₂ s v₁ v₂ h₁ h₂
  refine ⟨f, hf, hfix, fun s k => ?_⟩
  simpa only [one_mul] using (hfix s 1 k.val k.property).trans
    ((hf s).trans ((hf 0).symm.trans (hfix 0 1 k.val k.property).symm))

set_option maxHeartbeats 1000000 in
/-- On a parabolic-compact decomposition the value is the normalized inducing
scalar times the factorwise translate of the identity tensor. -/
theorem sphericalShahidiSource_apply (s : ℂ) (f : source s π₁ π₂) (v₁ : V₁) (v₂ : V₂)
    (hf : eval s π₁ π₂ f 1 = pairTensor v₁ v₂)
    (hfix : ∀ g k, k ∈ K₀ → eval s π₁ π₂ f (g * k) = eval s π₁ π₂ f g)
    (X : Matrix (Fin (m + 1)) (Fin (n + 1)) F.Carrier)
    (g₁ : GeneralLinear (m + 1) F.Carrier) (g₂ : GeneralLinear (n + 1) F.Carrier)
    (k : GeneralLinear (m + 1 + (n + 1)) F.Carrier) (hk : k ∈ K₀) :
    eval s π₁ π₂ f (upper (m + 1) (n + 1) F.Carrier X * blockSum (g₁, g₂) * k) =
      (((((T₀).normalizedAbs g₁.val.det : ℝ) : ℂ) ^ ((s + (n + 1 : ℕ)) / 2)) *
        ((((T₀).normalizedAbs g₂.val.det : ℝ) : ℂ) ^ (-((s + (m + 1 : ℕ)) / 2)))) •
        pairTensor (π₁ g₁ v₁) (π₂ g₂ v₂) := by
  let q := UnramifiedSection.upperP F m n X * UnramifiedSection.leviP F m n g₁ g₂
  have hq : (q : GeneralLinear (m + 1 + (n + 1)) F.Carrier) =
      upper (m + 1) (n + 1) F.Carrier X * blockSum (g₁, g₂) := by
    dsimp only [q]
    rw [Subgroup.coe_mul, UnramifiedSection.leviP_val]
    rfl
  have h₁ : (B₀).leviProjection F.Carrier q 0 = g₁ := by
    change UnramifiedSection.leviFirst F m n q = g₁
    dsimp only [q]
    rw [UnramifiedSection.leviFirst_mul, UnramifiedSection.leviFirst_upperP,
      UnramifiedSection.leviFirst_leviP, one_mul]
  have h₂ : (B₀).leviProjection F.Carrier q 1 = g₂ := by
    change UnramifiedSection.leviSecond F m n q = g₂
    dsimp only [q]
    rw [UnramifiedSection.leviSecond_mul, UnramifiedSection.leviSecond_upperP,
      UnramifiedSection.leviSecond_leviP, one_mul]
  rw [← hq, hfix _ _ hk, ← mul_one (q : GeneralLinear (m + 1 + (n + 1)) F.Carrier),
    (T₀).shahidiSource_covariant hm hn s π₁ π₂ f q 1,
    hf, blockTensor_pairTensor, h₁, h₂]
  rfl

private theorem balanced_scalar (m n : ℕ) (s : ℂ) {x y : ℝ} (hx : 0 < x) (hy : 0 < y)
    (hxy : x * y = 1) :
    (x : ℂ) ^ ((s + (n + 1 : ℕ)) / 2) * (y : ℂ) ^ (-((s + (m + 1 : ℕ)) / 2)) =
      ((x ^ (n + 1) / y ^ (m + 1) : ℝ) : ℂ) ^
        ((1 : ℂ) / 2 + s / ((m + n + 2 : ℕ) : ℂ)) := by
  have hlogy : Complex.log (y : ℂ) = -Complex.log (x : ℂ) := by
    rw [← inv_eq_of_mul_eq_one_right hxy, ← Complex.ofReal_log (inv_nonneg.mpr hx.le),
      Real.log_inv, Complex.ofReal_neg, Complex.ofReal_log hx.le]
  have hδ : 0 < x ^ (n + 1) / y ^ (m + 1) := by positivity
  have hlogδ : Complex.log ((x ^ (n + 1) / y ^ (m + 1) : ℝ) : ℂ) =
      ((m + n + 2 : ℕ) : ℂ) * Complex.log (x : ℂ) := by
    rw [← Complex.ofReal_log hδ.le, Real.log_div (pow_ne_zero _ hx.ne') (pow_ne_zero _ hy.ne'),
      Real.log_pow, Real.log_pow, Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_mul,
      Complex.ofReal_natCast, Complex.ofReal_natCast, Complex.ofReal_log hx.le,
      Complex.ofReal_log hy.le, hlogy]
    push_cast
    ring
  rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hx.ne'),
    Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hy.ne'), ← Complex.exp_add,
    Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hδ.ne'), hlogδ, hlogy]
  congr 1
  have hmn : ((m + n + 2 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast (by omega : m + n + 2 ≠ 0)
  field_simp [hmn]
  push_cast
  ring

set_option maxHeartbeats 1000000 in
/-- The inducing scalar on the determinant-norm-one cell is the same scalar
as in the parabolic-modulus parametrization of the unramified open-cell sum. -/
theorem sphericalShahidiSource_apply_balanced
    (s : ℂ) (f : source s π₁ π₂) (v₁ : V₁) (v₂ : V₂)
    (hf : eval s π₁ π₂ f 1 = pairTensor v₁ v₂)
    (hfix : ∀ g k, k ∈ K₀ → eval s π₁ π₂ f (g * k) = eval s π₁ π₂ f g)
    (X : Matrix (Fin (m + 1)) (Fin (n + 1)) F.Carrier)
    (g₁ : GeneralLinear (m + 1) F.Carrier) (g₂ : GeneralLinear (n + 1) F.Carrier)
    (k : GeneralLinear (m + 1 + (n + 1)) F.Carrier) (hk : k ∈ K₀)
    (hg : (T₀).determinantNorm _ (upper (m + 1) (n + 1) F.Carrier X * blockSum (g₁, g₂) * k) = 1) :
    eval s π₁ π₂ f (upper (m + 1) (n + 1) F.Carrier X * blockSum (g₁, g₂) * k) =
      ((twoBlockModulus F g₁ g₂ : ℝ) : ℂ) ^ ((1 : ℂ) / 2 + s / ((m + n + 2 : ℕ) : ℂ)) •
        pairTensor (π₁ g₁ v₁) (π₂ g₂ v₂) := by
  have hu : (T₀).determinantNorm _ (upper (m + 1) (n + 1) F.Carrier X) = 1 :=
    OpenCell.determinantNorm_upperUnipotent (Unramified.uniformizerUnit_isUniformizingElement F)
      ⟨_, upper_mem_upperUnipotent _ _ _ X⟩
  rw [map_mul, map_mul, hu, one_mul, determinantNorm_eq_one_of_mem_integralSubgroup _ hk,
    mul_one] at hg
  have hprod : (T₀).determinantNorm _ g₁ * (T₀).determinantNorm _ g₂ = 1 := by
    simpa only [PadicField.TopologicalData.determinantNorm,
      MonoidHom.comp_apply, Derivative.JacquetNormalization.determinant_blockSum, map_mul] using hg
  have hxy : (T₀).normalizedAbs g₁.val.det * (T₀).normalizedAbs g₂.val.det = 1 := by
    change (((T₀).determinantNorm _ g₁ : ℝ≥0) : ℝ) *
      (((T₀).determinantNorm _ g₂ : ℝ≥0) : ℝ) = 1
    rw [← NNReal.coe_mul, ← Units.val_mul, hprod]
    rfl
  have hx : 0 < (T₀).normalizedAbs g₁.val.det :=
    (T₀).normalizedAbs_pos (determinant g₁).ne_zero
  have hy : 0 < (T₀).normalizedAbs g₂.val.det :=
    (T₀).normalizedAbs_pos (determinant g₂).ne_zero
  rw [sphericalShahidiSource_apply F π₁ π₂ s f v₁ v₂ hf hfix X g₁ g₂ k hk,
    balanced_scalar m n s hx hy hxy]
  rfl

end Langlands.Shahidi
