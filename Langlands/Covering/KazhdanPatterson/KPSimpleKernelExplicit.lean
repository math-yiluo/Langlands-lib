import Langlands.Covering.KazhdanPatterson.KPSimpleTestVector
import Langlands.Covering.KazhdanPatterson.KPRootKernelUnramified

/-! # The constant of the composite of the two operators of a simple reflection -/

noncomputable section

open MeasureTheory
open scoped NNReal Topology

namespace Langlands.KazhdanPatterson

open GeneralLinear (BlockShape permutation simpleReflection)
open GeneralLinear.BlockShape (singletons)
open GeneralLinear.Iwasawa (diagonalUnits)
open GeneralLinear.PositiveSpherical (ne_of_succ)
open NormalizedTwoCocycle.Extension (inl projection sectionMap)

attribute [local instance] trivialCoefficientAction

universe u

/-! ### Root power characters on roots of unity -/

section RootsOfUnity

variable {F A : Type*} [Field F] [CommGroup A] {r : ℕ}
  (σ : CentralTwoCocycle (GeneralLinear r F) A)
  (H : Fˣ →* Fˣ →* A) (c : ℤ) (n : ℕ) (hA : ∀ a : A, a ^ n = 1)
  (hσ : ∀ t u : Fin r → Fˣ, σ (diagonalUnits t, diagonalUnits u) = torusPairing H c t u)

/-- A root power character is trivial on the `n`-th roots of unity. -/
theorem kpRootPowerCharacter_apply_of_pow_eq_one
    (ω : Subgroup.center (leviPreimage (singletons r) σ) →* ℂˣ) (i j : Fin r) {y : Fˣ}
    (hy : y ^ n = 1) : kpRootPowerCharacter σ H c n hA hσ ω i j y = 1 := by
  have h : kpTorusPowerSection σ H c n hA hσ (kpRootDiagonal i j y) = 1 := by
    apply Subtype.ext
    apply Subtype.ext
    change sectionMap σ (diagonalUnits ((kpRootDiagonal i j y) ^ n)) = 1
    rw [← map_pow, hy, map_one, map_one]
    rfl
  rw [kpRootPowerCharacter, MonoidHom.comp_apply, MonoidHom.comp_apply, h, map_one]

end RootsOfUnity

/-! ### Unramified characters -/

section Unramified

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]

local notation "‖" x "‖ₐ" => LocalField.residueNormalizedAbsoluteValue F x
local notation "𝔮" => (LocalField.residueCardinality F : ℝ)

/-- Two characters of `Fˣ` that are trivial on the units of absolute value `1` and agree at the
uniformizer are equal. -/
theorem eq_of_unramified {χ χ' : Fˣ →* ℂˣ} (h : ∀ y : Fˣ, ‖(y : F)‖ₐ = 1 → χ y = 1)
    (h' : ∀ y : Fˣ, ‖(y : F)‖ₐ = 1 → χ' y = 1)
    (hϖ : χ (kpUniformizerUnit F) = χ' (kpUniformizerUnit F)) : χ = χ' := by
  refine MonoidHom.ext fun y => ?_
  obtain ⟨k, hk⟩ := exists_residueAbs_eq_zpow (Units.ne_zero y)
  have hu : ‖((y * kpUniformizerUnit F ^ k : Fˣ) : F)‖ₐ = 1 := by
    rw [Units.val_mul, map_mul, Units.val_zpow_eq_zpow_val, map_zpow₀,
      residueAbs_kpUniformizerUnit, hk, ← mul_zpow, mul_inv_cancel₀ residueCard_pos.ne', one_zpow]
  have e := h _ hu
  have e' := h' _ hu
  rw [map_mul, map_zpow, hϖ] at e
  rw [map_mul, map_zpow] at e'
  exact mul_right_cancel (e.trans e'.symm)

/-- The absolute value character is trivial on the units of absolute value `1`. -/
theorem kpAbsoluteValueCharacter_of_residueAbs_eq_one {y : Fˣ} (hy : ‖(y : F)‖ₐ = 1) :
    kpAbsoluteValueCharacter F y = 1 :=
  Units.ext (by rw [kpAbsoluteValueCharacter_apply, hy, Complex.ofReal_one, Units.val_one])

theorem kpAbsoluteValueCharacter_kpUniformizerUnit :
    ((kpAbsoluteValueCharacter F (kpUniformizerUnit F) : ℂˣ) : ℂ) = (𝔮 : ℂ)⁻¹ := by
  rw [kpAbsoluteValueCharacter_apply, residueAbs_kpUniformizerUnit, Complex.ofReal_inv]

/-- An unramified character is the absolute value character when its value at the uniformizer is
`q⁻¹`, and the inverse of the absolute value character when this value is `q`. -/
theorem eq_kpAbsoluteValueCharacter_of_unramified {χ : Fˣ →* ℂˣ}
    (h : ∀ y : Fˣ, ‖(y : F)‖ₐ = 1 → χ y = 1)
    (hX : ((χ (kpUniformizerUnit F) : ℂˣ) : ℂ) = (𝔮 : ℂ)⁻¹) : χ = kpAbsoluteValueCharacter F :=
  eq_of_unramified h (fun _ hy => kpAbsoluteValueCharacter_of_residueAbs_eq_one hy)
    (Units.ext (by rw [hX, kpAbsoluteValueCharacter_kpUniformizerUnit]))

theorem eq_inv_kpAbsoluteValueCharacter_of_unramified {χ : Fˣ →* ℂˣ}
    (h : ∀ y : Fˣ, ‖(y : F)‖ₐ = 1 → χ y = 1)
    (hX : ((χ (kpUniformizerUnit F) : ℂˣ) : ℂ) = (𝔮 : ℂ)) :
    χ = (kpAbsoluteValueCharacter F)⁻¹ :=
  eq_of_unramified h
    (fun _ hy => by rw [MonoidHom.inv_apply, kpAbsoluteValueCharacter_of_residueAbs_eq_one hy,
      inv_one])
    (Units.ext (by
      rw [hX, MonoidHom.inv_apply, Units.val_inv_eq_inv_val,
        kpAbsoluteValueCharacter_kpUniformizerUnit, inv_inv]))

end Unramified

/-! ### The kernel -/

section Kernel

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {m n : ℕ} {σ : CentralTwoCocycle (GeneralLinear (m + 1) F) (rootsOfUnity n F)}
  {D : LocalSplitData (projection σ)} {ε : FaithfulCoefficientCharacter (rootsOfUnity n F)}
  (hn : (n : F) ≠ 0)

local notation "‖" x "‖ₐ" => LocalField.residueNormalizedAbsoluteValue F x
local notation "𝔮" => (LocalField.residueCardinality F : ℝ)
local notation "𝒱" => ValuativeRel.valuation F

namespace KPPrincipalSeriesCharacter

variable (P : KPPrincipalSeriesCharacter σ D ε)
  {k k' : Fin (m + 1)} (hk : k.val + 1 = k'.val)
  {g : σ.Extension} (hg : projection σ g = permutation (m + 1) F (simpleReflection k k'))
  (H : Fˣ →* Fˣ →* rootsOfUnity n F) (c : ℤ) (hA : ∀ a : rootsOfUnity n F, a ^ n = 1)
  (hσ : ∀ t v : Fin (m + 1) → Fˣ, σ (diagonalUnits t, diagonalUnits v) = torusPairing H c t v)

include hA hσ in
/-- **The kernel, explicitly.** Suppose that the canonical coroot lift at the simple root has the
defect of the cocycle section and that every symbol radical is an `n`-th power. Then the kernel
of the composite constant at level `M` is the kernel `Φ_ρ` of the root power character
`χ_α`, at radius `ρ = |ϖ|^M`: for `d = 1 + t s ≠ 0` the middle factor `t̃(t, s)` is central exactly
when `d` is an `n`-th power `yⁿ`, and then `δ^{1/2}(t̃) ω(t̃) = |d|⁻¹ χ_α(y)⁻¹`. -/
theorem simpleCompositeKernel_eq_kpRootKernel (hD : KPCorootSectionDefect σ (ne_of_succ hk))
    (hrad : ∀ a : Fˣ, (∀ b, H a b = 1) → ∃ u : Fˣ, u ^ n = a) (ϖ : Fˣ) (M : ℕ) (t s : F) :
    P.simpleCompositeKernel hn hk hg ϖ M t s =
      kpRootKernel n (kpRootPowerCharacter σ H c n hA hσ P.centralCharacter k k')
        (‖(ϖ : F)‖ₐ ^ M) t s := by
  classical
  have hχ : ∀ y : Fˣ, y ^ n = 1 →
      kpRootPowerCharacter σ H c n hA hσ P.centralCharacter k k' y = 1 := fun y hy =>
    kpRootPowerCharacter_apply_of_pow_eq_one σ H c n hA hσ P.centralCharacter k k' hy
  have hval : 𝒱 (t * (1 + t * s)⁻¹) ≤ 𝒱 (ϖ : F) ^ M ↔
      ‖t * (1 + t * s)⁻¹‖ₐ ≤ ‖(ϖ : F)‖ₐ ^ M := by
    rw [← map_pow, ← map_pow]
    exact valuation_le_iff_residueAbs_le
  unfold simpleCompositeKernel kpRootKernel
  by_cases hd : 1 + t * s = 0
  · rw [dite_eq_left hd, hd, kpPowerValue_zero, mul_zero, ite_self]
  rw [dite_eq_right hd]
  by_cases hpow : ∃ y : Fˣ, (y : F) ^ n = 1 + t * s
  · obtain ⟨y, hy⟩ := hpow
    have htor := kpSimpleCompositeTorus_eq_inv_sectionMap hn hk hg H c hA hσ hD t s y hy
    set z := kpTorusPowerSection σ H c n hA hσ (kpRootDiagonal k k' y) with hzdef
    have hzl : (⟨kpSimpleCompositeTorus hn hk g t s, kpSimpleCompositeTorus_mem hn hk hg t s hd⟩ :
        leviPreimage (singletons (m + 1)) σ) =
          ((z⁻¹ : Subgroup.center (leviPreimage (singletons (m + 1)) σ)) :
            leviPreimage (singletons (m + 1)) σ) := by
      apply Subtype.ext
      change kpSimpleCompositeTorus hn hk g t s = _
      rw [htor]
      rfl
    have hcen : (⟨kpSimpleCompositeTorus hn hk g t s, kpSimpleCompositeTorus_mem hn hk hg t s hd⟩ :
        leviPreimage (singletons (m + 1)) σ) ∈
          Subgroup.center (leviPreimage (singletons (m + 1)) σ) := by
      rw [hzl]
      exact (z⁻¹).property
    by_cases hv : ‖t * (1 + t * s)⁻¹‖ₐ ≤ ‖(ϖ : F)‖ₐ ^ M
    · rw [dite_eq_left ⟨hcen, hval.mpr hv⟩, ite_eq_left hv]
      have hzc : (⟨_, hcen⟩ : Subgroup.center (leviPreimage (singletons (m + 1)) σ)) = z⁻¹ :=
        Subtype.ext hzl
      have hδ := kpTorusHalfModulus_kpRootDiagonal (D := D) hn hk hg
        ⟨kpSimpleCompositeTorus hn hk g t s, kpSimpleCompositeTorus_mem hn hk hg t s hd⟩
        (Units.mk0 _ hd)⁻¹ (projection_kpSimpleCompositeTorus hn hk hg t s (Units.mk0 _ hd) rfl)
      have habs : ((BaseChange.residueAbsoluteNNReal F
          (((Units.mk0 _ hd)⁻¹ : Fˣ) : F) : ℝ≥0) : ℝ) = (‖1 + t * s‖ₐ)⁻¹ := by
        change ‖(((Units.mk0 _ hd)⁻¹ : Fˣ) : F)‖ₐ = _
        rw [Units.val_inv_eq_inv_val, Units.val_mk0, map_inv₀]
      rw [hzc, hδ, habs, map_inv, Units.val_inv_eq_inv_val]
      rw [← hy, kpPowerValue_pow hχ]
      rfl
    · rw [dite_eq_right (fun h => hv (hval.mp h.2)), ite_eq_right hv]
  · rw [dite_eq_right, kpPowerValue_of_not hpow, mul_zero, ite_self]
    rintro ⟨hz, -⟩
    apply hpow
    have hsym := symbol_eq_one_of_kpSimpleCompositeTorus_mem_center hn hk hg H c hσ t s
      (Units.mk0 _ hd) rfl (fun x hx =>
        (congrArg Subtype.val (Subgroup.mem_center_iff.mp hz ⟨x, hx⟩)).symm)
    obtain ⟨u, hu⟩ := hrad _ hsym
    exact ⟨u, by rw [← Units.val_pow_eq_pow_val, hu, Units.val_mk0]⟩

include hk in
/-- The multiplier of the regularized operator of a simple reflection is `kpRootMultiplier` of
the root power character. -/
theorem simpleMultiplier_eq_kpRootMultiplier :
    P.simpleMultiplier hn hg H c hA hσ =
      kpRootMultiplier n (kpRootPowerCharacter σ H c n hA hσ P.centralCharacter k k') :=
  funext fun y => P.simpleMultiplier_eq hn hk hg H c hA hσ y

include hk in
/-- The multiplier of the regularized operator of the Weyl twist is `kpRootMultiplier` of the
inverse of the root power character. -/
theorem weylTwist_simpleMultiplier_eq_kpRootMultiplier :
    (P.weylTwist hg).simpleMultiplier hn (projection_inv_of_simpleReflection hg) H c hA hσ =
      kpRootMultiplier n (kpRootPowerCharacter σ H c n hA hσ P.centralCharacter k k')⁻¹ :=
  funext fun y => by
    rw [P.weylTwist_simpleMultiplier_eq hn hk hg H c hA hσ y, kpRootMultiplier_inv_apply]

variable [MeasurableSpace F] [BorelSpace F] (μ : Measure F) [μ.IsAddHaarMeasure]

include hA hσ in
/-- **The composite constant is nonzero.** Let `χ_α` be the root power character of the central
character at the simple root. Under the hypotheses of `simpleCompositeKernel_eq_kpRootKernel`,
with a primitive `n`-th root of unity in `F`, if `ʷω ≠ ω` and `χ_α` is neither trivial nor the
absolute value character nor its inverse, the composite of the two regularized operators of the
simple reflection is a nonzero multiple of the identity. -/
theorem exists_compositeSimpleScalar_eq_ne_zero
    (hP : kpWeylTwist σ hg P.centralCharacter ≠ P.centralCharacter)
    (hD : KPCorootSectionDefect σ (ne_of_succ hk))
    (hrad : ∀ a : Fˣ, (∀ b, H a b = 1) → ∃ u : Fˣ, u ^ n = a) {ζ : F}
    (hζ : IsPrimitiveRoot ζ n)
    (hχ₁ : kpRootPowerCharacter σ H c n hA hσ P.centralCharacter k k' ≠ 1)
    (hχ₂ : kpRootPowerCharacter σ H c n hA hσ P.centralCharacter k k' ≠
      kpAbsoluteValueCharacter F)
    (hχ₃ : kpRootPowerCharacter σ H c n hA hσ P.centralCharacter k k' ≠
      (kpAbsoluteValueCharacter F)⁻¹) :
    ∃ C : ℂ, C ≠ 0 ∧
      ∀ f x, P.compositeSimpleScalar hn hk hg H c hA hσ μ f x = C * P.scalarValue hn f x := by
  obtain ⟨ϖ, hϖ⟩ := GeneralLinear.Iwasawa.exists_isUniformizingElement F
  obtain ⟨C, hC, M, -, -, hreg, hG, hCeq⟩ :=
    P.exists_compositeSimpleScalar_eq_kernel hn hk hg H c hA hσ hϖ μ hP
  refine ⟨C, ?_, hC⟩
  have hker := P.simpleCompositeKernel_eq_kpRootKernel hn hk hg H c hA hσ hD hrad ϖ M
  have hκ := P.simpleMultiplier_eq_kpRootMultiplier hn hk hg H c hA hσ
  have hκ' := P.weylTwist_simpleMultiplier_eq_kpRootMultiplier hn hk hg H c hA hσ
  set χα := kpRootPowerCharacter σ H c n hA hσ P.centralCharacter k k' with hχαdef
  simp only [hker, hκ, hκ'] at hreg hG hCeq
  have hρ : ‖(ϖ : F)‖ₐ ^ M = ‖(ϖ : F) ^ M‖ₐ := (map_pow _ _ _).symm
  rw [hρ] at hreg hG hCeq
  obtain ⟨hreg₁, hG₁, hCC⟩ := kpRootKernel_normalize μ (pow_ne_zero M (Units.ne_zero ϖ)) hreg hG
  have hC' : C = kpRootKernelConstant n χα μ 1 := hCeq.trans hCC
  rw [hC']
  have hn0 : n ≠ 0 := fun h => hn (by rw [h, Nat.cast_zero])
  have hχ : ∀ y : Fˣ, y ^ n = 1 → χα y = 1 := fun y hy =>
    kpRootPowerCharacter_apply_of_pow_eq_one σ H c n hA hσ P.centralCharacter k k' hy
  by_cases hram : ∃ y₀ : Fˣ, ‖(y₀ : F)‖ₐ = 1 ∧ χα y₀ ≠ 1
  · obtain ⟨y₀, hy₀, hχy₀⟩ := hram
    exact kpRootKernelConstant_ne_zero_of_ramified μ hn0 hχ hy₀ hχy₀ hreg₁ hG₁
  · push Not at hram
    have hX : χα (kpUniformizerUnit F) ≠ 1 := fun h =>
      hχ₁ (eq_of_unramified hram (fun _ _ => rfl) (by rw [h, MonoidHom.one_apply]))
    have hXq : ((χα (kpUniformizerUnit F) : ℂˣ) : ℂ) ≠ (𝔮 : ℂ) := fun h =>
      hχ₃ (eq_inv_kpAbsoluteValueCharacter_of_unramified hram h)
    have hXq' : ((χα (kpUniformizerUnit F) : ℂˣ) : ℂ) ≠ (𝔮 : ℂ)⁻¹ := fun h =>
      hχ₂ (eq_kpAbsoluteValueCharacter_of_unramified hram h)
    exact kpRootKernelConstant_ne_zero_of_unramified μ hn hζ hram hX hXq hXq' hreg₁ hG₁

end KPPrincipalSeriesCharacter

end Kernel

end Langlands.KazhdanPatterson

end
