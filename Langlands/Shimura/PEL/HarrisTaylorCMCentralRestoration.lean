import Langlands.Representation.Archimedean.GKModule
import Langlands.Representation.Twist.Definitions
import Langlands.Shimura.PEL.HarrisTaylorCMCentralWeights

/-! # Restoring the split central direction in Harris relative cohomology -/

noncomputable section

set_option autoImplicit false

namespace Langlands.Shimura

open Langlands.Archimedean

attribute [local instance 100] LieRing.ofAssociativeRing

variable {n : ℕ} {I : Type} [DecidableEq I] {d : I}
  {V : Type} [AddCommGroup V] [Module ℂ V]

local notation "Gℝ" => HarrisRealGroup n I d
local notation "K∞" => harrisKInfinity n I d
local notation "Kc" => harrisUnitaryCompact n I d
local notation "𝔤" => HarrisLieAlgebra n I
local notation "𝔤¹" => HarrisUnitaryLieAlgebra n I
local notation "j" => AlgebraInvolution.unitaryInclusion (harrisArchimedeanInvolution n I d)

/-- Extend the compact action with inverse scalar weight `m`. -/
def harrisCentralTwistCompact (hn : 0 < n) (m : ℤ)
    (πK : Representation ℂ Kc V) : Representation ℂ K∞ V :=
  let χ := (Units.map Complex.ofRealHom.toMonoidHom).comp ((zpowGroupHom (-m)).comp
    ((harrisAbsMultiplierRoot n I d).comp (K∞).subtype))
  Langlands.twist χ (πK.comp (harrisKInfinityUnitaryProjection n I d hn))

/-- Extend the infinitesimal action by the derivative of the inverse weight. -/
def harrisCentralTwistLie (m : ℤ) (π : 𝔤¹ →ₗ⁅ℂ⁆ Module.End ℂ V) : 𝔤 →ₗ⁅ℂ⁆ Module.End ℂ V where
  toFun X := π (harrisUnitaryLieProjection n I X) +
    (-(m : ℂ) * (X.factor / 2)) • (1 : Module.End ℂ V)
  map_add' X Y := by
    change π (harrisUnitaryLieProjection n I (X + Y)) +
        (-(m : ℂ) * ((X.factor + Y.factor) / 2)) • (1 : Module.End ℂ V) =
      π (harrisUnitaryLieProjection n I X) + (-(m : ℂ) * (X.factor / 2)) • (1 : Module.End ℂ V) +
        (π (harrisUnitaryLieProjection n I Y) + (-(m : ℂ) * (Y.factor / 2)) • (1 : Module.End ℂ V))
    rw [map_add, map_add, add_div, mul_add, add_smul]
    abel
  map_smul' c X := by
    change π (harrisUnitaryLieProjection n I (c • X)) +
        (-(m : ℂ) * ((c * X.factor) / 2)) • (1 : Module.End ℂ V) =
      c • (π (harrisUnitaryLieProjection n I X) + (-(m : ℂ) * (X.factor / 2)) • (1 : Module.End ℂ V))
    rw [map_smul, map_smul, mul_div_assoc, smul_add, smul_smul, mul_left_comm (-(m : ℂ)) c]
  map_lie' := by
    intro X Y
    have hzero : (⁅X, Y⁆ : 𝔤).factor = 0 := by
      change X.factor * Y.factor - Y.factor * X.factor = 0
      rw [mul_comm X.factor Y.factor, sub_self]
    change π (harrisUnitaryLieProjection n I ⁅X, Y⁆) +
        (-(m : ℂ) * ((⁅X, Y⁆ : 𝔤).factor / 2)) • (1 : Module.End ℂ V) = _
    rw [hzero, zero_div, mul_zero, zero_smul, add_zero, LieHom.map_lie, LieHom.map_lie]
    let a := π (harrisUnitaryLieProjection n I X)
    let b := π (harrisUnitaryLieProjection n I Y)
    let α := -(m : ℂ) * (X.factor / 2)
    let β := -(m : ℂ) * (Y.factor / 2)
    change ⁅a, b⁆ = ⁅a + α • (1 : Module.End ℂ V), b + β • (1 : Module.End ℂ V)⁆
    simp only [LieRing.of_associative_ring_bracket, add_mul, mul_add,
      Algebra.smul_mul_assoc, Algebra.mul_smul_comm, one_mul, mul_one, smul_add, smul_smul,
      mul_comm α β]
    abel

@[simp]
theorem harrisCentralTwistCompact_inclusion (hn : 0 < n) (m : ℤ)
    (πK : Representation ℂ Kc V) (k : Kc) :
    harrisCentralTwistCompact hn m πK (harrisUnitaryCompactInclusion n I d k) = πK k := by
  have hroot : harrisAbsMultiplierRoot n I d (j k.val) = 1 := by
    apply Units.ext
    change √|(1 : ℝ)| = 1
    simp
  change (((Units.map Complex.ofRealHom.toMonoidHom)
      ((harrisAbsMultiplierRoot n I d (j k.val)) ^ (-m))) : ℂ) •
        πK (harrisKInfinityUnitaryProjection n I d hn (harrisUnitaryCompactInclusion n I d k)) = _
  rw [harrisKInfinityUnitaryProjection_compactInclusion, hroot, one_zpow, map_one,
    Units.val_one, one_smul]

omit [DecidableEq I] in
@[simp]
theorem harrisCentralTwistLie_inclusion (m : ℤ)
    (π : 𝔤¹ →ₗ⁅ℂ⁆ Module.End ℂ V) (X : 𝔤¹) :
    harrisCentralTwistLie m π (harrisUnitaryLieInclusion n I X) = π X := by
  change π (harrisUnitaryLieProjection n I (harrisUnitaryLieInclusion n I X)) +
    (-(m : ℂ) * ((0 : ℂ) / 2)) • (1 : Module.End ℂ V) = π X
  simp

/-- The extended actions are irreducible when the norm-one actions are irreducible. -/
theorem harrisCentralTwist_irreducible (hn : 0 < n) (m : ℤ)
    (πK : Representation ℂ Kc V) (π : 𝔤¹ →ₗ⁅ℂ⁆ Module.End ℂ V)
    (h : IsIrreducibleGKModule πK π) :
    IsIrreducibleGKModule (harrisCentralTwistCompact hn m πK) (harrisCentralTwistLie m π) := by
  refine ⟨h.1, fun U hK hL => h.2 U ?_ ?_⟩
  · intro k v hv
    simpa only [harrisCentralTwistCompact_inclusion] using
      hK (harrisUnitaryCompactInclusion n I d k) v hv
  · intro X v hv
    simpa only [harrisCentralTwistLie_inclusion] using hL (harrisUnitaryLieInclusion n I X) v hv

/-- Admissibility of the extended compact action follows by restriction of intertwiners. -/
theorem harrisCentralTwist_admissible (hn : 0 < n) (m : ℤ)
    (πK : Representation ℂ Kc V) (h : IsAdmissibleGKModule πK) :
    IsAdmissibleGKModule (harrisCentralTwistCompact hn m πK) := by
  intro r τ hτ
  let ι := harrisUnitaryCompactInclusion n I d
  have hι : Continuous ι := by
    exact ((continuous_subtype_val.comp continuous_subtype_val).prodMk
      continuous_const).subtype_mk _ |>.subtype_mk _
  have := h r (τ.comp ι) (hτ.comp hι)
  let A := gkIntertwiners (harrisCentralTwistCompact hn m πK) r τ
  let B := gkIntertwiners πK r (τ.comp ι)
  have hAB : A ≤ B := by
    intro T hT k x
    change T ((τ (ι k)).mulVec x) = πK k (T x)
    have he := hT (ι k) x
    simpa only [ι, harrisCentralTwistCompact_inclusion] using he
  exact Module.Finite.of_injective (Submodule.inclusion hAB) (Submodule.inclusion_injective hAB)

/-- Reinsertion of the split center, with the module properties of the extended actions and
the relative-cohomology consequence of the coefficient weight decomposition. -/
def HarrisCentralCohomologyRestorationStatement (n : ℕ) (I : Type) [Fintype I] [DecidableEq I]
    (d : I) : Prop :=
  ∀ (hn : 0 < n),
    (harrisPair n I d).IsCompatible ∧ (harrisUnitaryStabilizerPair n I d).IsCompatible ∧
    ∀ (V : Type) [AddCommGroup V] [Module ℂ V]
      (πK : Representation ℂ (harrisUnitaryCompact n I d) V)
      (π : HarrisUnitaryLieAlgebra n I →ₗ⁅ℂ⁆ Module.End ℂ V)
      (_ : (harrisUnitaryStabilizerPair n I d).IsGKModule πK π)
      (_ : (harrisUnitaryStabilizerPair n I d).IsUnitarizable πK π),
      (∀ m : ℤ,
        (harrisPair n I d).IsGKModule (harrisCentralTwistCompact hn m πK) (harrisCentralTwistLie m π) ∧
        IsHarrisEssentiallyUnitarizable (harrisCentralTwistCompact hn m πK) (harrisCentralTwistLie m π)) ∧
      ∀ (W : Type) [AddCommGroup W] [Module ℂ W] [Module.Finite ℂ W]
        (τ : Representation ℂ (HarrisRealGroup n I d) W)
        (ξ : HarrisLieAlgebra n I →ₗ⁅ℂ⁆ Module.End ℂ W)
        (_ : IsHarrisDifferential τ ξ) (_ : HasHarrisCentralWeightDecomposition τ ξ) (i : ℕ),
        Nontrivial ((harrisUnitaryStabilizerPair n I d).tensorCohomology πK π
          (τ.comp ((harrisArchimedeanInvolution n I d).unitaryInclusion.comp
            (harrisUnitaryCompact n I d).subtype)) (ξ.comp (harrisUnitaryLieInclusion n I)) i) →
        ∃ m : ℤ, Nontrivial (harrisTensorCohomology (harrisCentralTwistCompact hn m πK)
          (harrisCentralTwistLie m π) τ ξ i)

end Langlands.Shimura
