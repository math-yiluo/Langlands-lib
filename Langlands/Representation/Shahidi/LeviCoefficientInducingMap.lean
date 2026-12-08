import Langlands.Representation.Shahidi.LeviCoefficientNaturality
import Langlands.Representation.Shahidi.IntertwiningInduced

/-! # Naturality for two inducing factors

Transporting the two coefficient representations through maps of inducing
factors preserves the Shahidi source functions and pulls back their product
Whittaker functional. -/

noncomputable section

open MeasureTheory

namespace Langlands.Shahidi

open GeneralLinear Representation

universe uF uV

variable {F : Type uF} [Field F] {m n : ℕ}
variable {V₁ V₂ W₁ W₂ : Type uV}
  [AddCommGroup V₁] [Module ℂ V₁] [AddCommGroup V₂] [Module ℂ V₂]
  [AddCommGroup W₁] [Module ℂ W₁] [AddCommGroup W₂] [Module ℂ W₂]
variable {π₁ : Representation ℂ (GeneralLinear m F) V₁}
  {π₂ : Representation ℂ (GeneralLinear n F) V₂}
  {σ₁ : Representation ℂ (GeneralLinear m F) W₁}
  {σ₂ : Representation ℂ (GeneralLinear n F) W₂}

private def pairFactorMap (a₁ : π₁.IntertwiningMap σ₁) (a₂ : π₂.IntertwiningMap σ₂)
    (i : Fin 2) : (pairFamily π₁ π₂ i).IntertwiningMap (pairFamily σ₁ σ₂ i) :=
  match i with
  | 0 => a₁
  | 1 => a₂

/-- Tensoring inducing intertwiners gives an intertwiner of the pair
representations on the two-block Levi. -/
def pairIntertwiningMap (hm : 0 < m) (hn : 0 < n)
    (a₁ : π₁.IntertwiningMap σ₁) (a₂ : π₂.IntertwiningMap σ₂) :
    (pairRepresentation hm hn π₁ π₂).IntertwiningMap (pairRepresentation hm hn σ₁ σ₂) :=
  FiniteTensor.externalMap (pairFactorMap a₁ a₂)

/-- The product functional pulls back slot by slot. -/
theorem pairFunctional_comp_pairIntertwiningMap (hm : 0 < m) (hn : 0 < n)
    (a₁ : π₁.IntertwiningMap σ₁) (a₂ : π₂.IntertwiningMap σ₂)
    (ℓ₁ : W₁ →ₗ[ℂ] ℂ) (ℓ₂ : W₂ →ₗ[ℂ] ℂ) :
    (pairFunctional ℓ₁ ℓ₂).comp (pairIntertwiningMap hm hn a₁ a₂).toLinearMap =
      pairFunctional (ℓ₁.comp a₁.toLinearMap) (ℓ₂.comp a₂.toLinearMap) := by
  refine PiTensorProduct.ext (MultilinearMap.ext fun v => ?_)
  change pairFunctional ℓ₁ ℓ₂
      (pairIntertwiningMap hm hn a₁ a₂ (PiTensorProduct.tprod ℂ v)) =
    pairFunctional (ℓ₁.comp a₁.toLinearMap) (ℓ₂.comp a₂.toLinearMap) (PiTensorProduct.tprod ℂ v)
  rw [pairIntertwiningMap, FiniteTensor.externalMap_tprod, pairFunctional_tprod, pairFunctional_tprod]
  rfl

end Langlands.Shahidi

namespace Langlands.PadicField.TopologicalData

open Shahidi GeneralLinear HarmonicAnalysis Representation

variable {p : ℕ} [Fact p.Prime] {F : PadicField.{uF} p} (T : F.TopologicalData)
variable {m n : ℕ}
variable {V₁ V₂ W₁ W₂ : Type uV}
  [AddCommGroup V₁] [Module ℂ V₁] [AddCommGroup V₂] [Module ℂ V₂]
  [AddCommGroup W₁] [Module ℂ W₁] [AddCommGroup W₂] [Module ℂ W₂]
variable {π₁ : Representation ℂ (GeneralLinear (m + 1) F.Carrier) V₁}
  {π₂ : Representation ℂ (GeneralLinear (n + 1) F.Carrier) V₂}
  {σ₁ : Representation ℂ (GeneralLinear (m + 1) F.Carrier) W₁}
  {σ₂ : Representation ℂ (GeneralLinear (n + 1) F.Carrier) W₂}
variable (a₁ : π₁.IntertwiningMap σ₁) (a₂ : π₂.IntertwiningMap σ₂)

local notation "pos[" k "]" => Nat.add_one_pos k
local notation "B[" m ", " n "]" => twoBlocks (m + 1) (n + 1) pos[m] pos[n]

set_option maxHeartbeats 600000 in
private def mapSource (s : ℂ) (f : T.ShahidiSourceSpace pos[m] pos[n] s π₁ π₂) :
    T.ShahidiSourceSpace pos[m] pos[n] s σ₁ σ₂ := by
  letI := T.topology
  letI := T.generalLinearTopologicalGroup ((m + 1) + (n + 1))
  let J := pairIntertwiningMap pos[m] pos[n] a₁ a₂
  let j : (T.shahidiSourceInducing pos[m] pos[n] s π₁ π₂).IntertwiningMap
      (T.shahidiSourceInducing pos[m] pos[n] s σ₁ σ₂) :=
    { toLinearMap := J.toLinearMap
      isIntertwining' := fun g => LinearMap.ext fun z => by
        change J (T.shahidiSourceInducing pos[m] pos[n] s π₁ π₂ g z) =
          T.shahidiSourceInducing pos[m] pos[n] s σ₁ σ₂ g (J z)
        rw [T.isSourceCovariance_shahidiSource pos[m] pos[n] s π₁ π₂ g z,
          T.isSourceCovariance_shahidiSource pos[m] pos[n] s σ₁ σ₂ g (J z), map_smul]
        exact congrArg (_ • ·) (J.isIntertwining _ _ (B[m, n].leviProjection F.Carrier g) z) }
  exact Induction.smoothInducedMap (B[m, n].parabolic F.Carrier) j f

/-- Applying the pair intertwiner pointwise preserves the defining source
function set at each complex parameter. -/
theorem shahidiSourceFunctions_comp_pairIntertwiningMap (s : ℂ)
    {f : GeneralLinear (m + 1 + (n + 1)) F.Carrier → PiTensorProduct ℂ (pairCarrier V₁ V₂)}
    (hf : f ∈ T.shahidiSourceFunctions π₁ π₂ s) :
    pairIntertwiningMap pos[m] pos[n] a₁ a₂ ∘ f ∈ T.shahidiSourceFunctions σ₁ σ₂ s := by
  obtain ⟨f₀, rfl⟩ := hf
  exact ⟨mapSource T a₁ a₂ s f₀, rfl⟩

variable [MeasurableSpace F.Carrier]
variable {ψ : letI := T.topology; UnitaryAdditiveCharacter F.Carrier}
variable {μ μJ : Measure (Matrix (Fin (n + 1)) (Fin (m + 1)) F.Carrier)}
variable {μJ' : Measure (Matrix (Fin (m + 1)) (Fin (n + 1)) F.Carrier)}
variable {ℓ₁ : W₁ →ₗ[ℂ] ℂ} {ℓ₂ : W₂ →ₗ[ℂ] ℂ}

set_option maxHeartbeats 800000 in
/-- The coefficient of the larger source family gives the coefficient on the
pulled-back Whittaker forms. This applies to inclusions into induced
representations with a Whittaker extension. -/
theorem isLeviShahidiLocalCoefficientFor_pullback
    (hσ₁ : letI := T.topology; IsSmooth σ₁) (hσ₂ : letI := T.topology; IsSmooth σ₂)
    {C C₀ : RatFunc ℂ}
    (h : T.IsLeviShahidiLocalCoefficientFor σ₁ σ₂ ψ μ μJ μJ' ℓ₁ ℓ₂ C)
    (h₀ : T.IsLeviShahidiLocalCoefficientFor π₁ π₂ ψ μ μJ μJ'
      (ℓ₁.comp a₁.toLinearMap) (ℓ₂.comp a₂.toLinearMap) C₀) :
    T.IsLeviShahidiLocalCoefficientFor π₁ π₂ ψ μ μJ μJ'
      (ℓ₁.comp a₁.toLinearMap) (ℓ₂.comp a₂.toLinearMap) C := by
  let := T.topology
  let := T.leviTopologicalGroup B[m, n]
  unfold IsLeviShahidiLocalCoefficientFor at h h₀ ⊢
  have hpair := pairFunctional_comp_pairIntertwiningMap pos[m] pos[n] a₁ a₂ ℓ₁ ℓ₂
  rw [← hpair] at h₀ ⊢
  exact h.pullback (T.leviCompactOpenCofinal B[m, n]) (isSmooth_pairRepresentation pos[m] pos[n] hσ₁ hσ₂)
    (pairIntertwiningMap pos[m] pos[n] a₁ a₂)
    (fun s _ hf => T.shahidiSourceFunctions_comp_pairIntertwiningMap a₁ a₂ s hf) h₀

end Langlands.PadicField.TopologicalData
