import Langlands.Shimura.PEL.HarrisTaylorCMCompactComponents
import Langlands.Shimura.Unitary.HarrisUnitaryDomainOpen
import Langlands.Shimura.Unitary.HarrisUnitaryCentralSplitting

/-! # The positive-multiplier cosets of the real Harris domain -/

noncomputable section

open Set Topology

set_option autoImplicit false

namespace Langlands.Shimura

variable {n : ℕ} {I : Type} [DecidableEq I] {d : I}

local notation "σ" => harrisArchimedeanInvolution n I d
local notation "G" => HarrisRealGroup n I d
local notation "K" => harrisKInfinity n I d
local notation "j" => AlgebraInvolution.unitaryInclusion (harrisArchimedeanInvolution n I d)
local notation "ν" => AlgebraInvolution.multiplier (harrisArchimedeanInvolution n I d)
local notation "X₁" => HarrisUnitaryDomain n I d
local notation "X" => G ⧸ K

/-- The open real subgroup on which the multiplier is positive. -/
def harrisPositiveSubgroup (n : ℕ) (I : Type*) [DecidableEq I] (d : I) :
    Subgroup (HarrisRealGroup n I d) where
  carrier := {g | 0 < ((harrisArchimedeanInvolution n I d).multiplier g : ℝˣ).val}
  one_mem' := by simp
  mul_mem' {a b} ha hb := by
    change 0 < ((harrisArchimedeanInvolution n I d).multiplier (a * b) : ℝˣ).val
    rw [map_mul, Units.val_mul]
    exact mul_pos ha hb
  inv_mem' {a} ha := by
    change 0 < ((harrisArchimedeanInvolution n I d).multiplier a⁻¹ : ℝˣ).val
    rw [map_inv, Units.val_inv_eq_inv_val]
    exact inv_pos.mpr ha

local notation "P" => harrisPositiveSubgroup n I d

/-- Positivity of the multiplier is an open condition. -/
theorem isOpen_harrisPositiveSubgroup : IsOpen (P : Set G) :=
  isOpen_lt continuous_const
    (Units.continuous_val.comp (continuous_snd.comp continuous_subtype_val))

/-- Project to the coset space of the real positive-multiplier subgroup. -/
def harrisPositiveCoset (hn : 0 < n) : X → G ⧸ P :=
  Quotient.map' id fun x y h => by
    rw [QuotientGroup.leftRel_apply] at h ⊢
    exact harrisKInfinity_multiplier_pos n I d hn ⟨x⁻¹ * y, h⟩

@[simp]
theorem harrisPositiveCoset_mk (hn : 0 < n) (g : G) :
    harrisPositiveCoset (I := I) (d := d) hn (QuotientGroup.mk g) = QuotientGroup.mk g := rfl

/-- The projection to positive-multiplier cosets commutes with real translation. -/
theorem harrisPositiveCoset_smul (hn : 0 < n) (g : G) (x : X) :
    harrisPositiveCoset hn (g • x) = g • harrisPositiveCoset hn x := by
  induction x using QuotientGroup.induction_on
  rfl

private theorem harrisPositiveCoset_unitary (hn : 0 < n) (y : X₁) :
    harrisPositiveCoset hn (harrisUnitaryDomainInclusion y) = QuotientGroup.mk (1 : G) := by
  induction y using QuotientGroup.induction_on with
  | H u =>
    change QuotientGroup.mk (j u) = (QuotientGroup.mk 1 : G ⧸ P)
    apply QuotientGroup.eq.mpr
    change 0 < (ν ((j u)⁻¹ * 1)).val
    simp only [mul_one, map_inv]
    change 0 < ((1 : ℝˣ)⁻¹).val
    simp

/-- A translate of the unitary domain lies in the corresponding positive-multiplier coset. -/
theorem harrisPositiveCoset_translate (hn : 0 < n) (t : G) (y : X₁) :
    harrisPositiveCoset hn (t • harrisUnitaryDomainInclusion y) = QuotientGroup.mk t := by
  rw [harrisPositiveCoset_smul, harrisPositiveCoset_unitary]
  change QuotientGroup.mk (t * 1) = _
  rw [mul_one]

private def harrisPositiveKernelFactor (a : P) : (ν).ker :=
  ⟨a.val * (harrisSplitCentralScalar n I d (harrisAbsMultiplierRoot n I d a.val))⁻¹, by
      change ν (a.val * (harrisSplitCentralScalar n I d (harrisAbsMultiplierRoot n I d a.val))⁻¹) = 1
      have ha : 0 < (ν a.val).val := a.property
      have hr : harrisAbsMultiplierRoot n I d a.val ^ 2 = ν a.val := by
        apply Units.ext
        change √|(ν a.val).val| ^ 2 = (ν a.val).val
        rw [abs_of_pos ha, Real.sq_sqrt ha.le]
      rw [map_mul, map_inv, harrisSplitCentralScalar_multiplier, hr, mul_inv_cancel]⟩

private def harrisPositiveNormalization (a : P) : HarrisUnitaryGroup n I d :=
  (σ).unitaryEquivKernel.symm (harrisPositiveKernelFactor a)

private theorem harrisPositiveNormalization_mk (a : P) :
    harrisUnitaryDomainInclusion (QuotientGroup.mk (harrisPositiveNormalization a)) =
      (QuotientGroup.mk a.val : X) := by
  change QuotientGroup.mk (j (harrisPositiveNormalization a)) = _
  have he := congrArg Subtype.val ((σ).unitaryEquivKernel.apply_symm_apply
    (harrisPositiveKernelFactor a))
  change j (harrisPositiveNormalization a) =
    a.val * (harrisSplitCentralScalar n I d (harrisAbsMultiplierRoot n I d a.val))⁻¹ at he
  rw [he, QuotientGroup.mk_mul_of_mem _ ((K).inv_mem (harrisSplitCentralScalar_mem n I d _))]

/-- Every point over the coset of `t` has a norm-one representative after translating by `t`. -/
theorem exists_harrisUnitaryDomain_translate (hn : 0 < n) (t : G) {x : X}
    (hx : harrisPositiveCoset hn x = QuotientGroup.mk t) :
    ∃ y : X₁, t • harrisUnitaryDomainInclusion y = x := by
  induction x using QuotientGroup.induction_on with
  | H a =>
    let p : P := ⟨t⁻¹ * a, QuotientGroup.eq.mp hx.symm⟩
    refine ⟨QuotientGroup.mk (harrisPositiveNormalization p), ?_⟩
    rw [harrisPositiveNormalization_mk]
    change QuotientGroup.mk (t * (t⁻¹ * a)) = _
    rw [mul_inv_cancel_left]

end Langlands.Shimura
