import Langlands.Representation.Shahidi.LeviCoefficientInducingMap
import Langlands.Representation.Shahidi.LeviLocalCoefficientExistenceProof

/-! # Transport of the stabilized coefficient between carrier universes -/

noncomputable section
set_option autoImplicit false
open MeasureTheory

namespace Langlands.Shahidi

open GeneralLinear Representation Whittaker

universe uF uV uW

variable {F : Type uF} [Field F] {m n : ℕ}
variable {V₁ V₂ : Type uV} {W₁ W₂ : Type uW}
  [AddCommGroup V₁] [Module ℂ V₁] [AddCommGroup V₂] [Module ℂ V₂]
  [AddCommGroup W₁] [Module ℂ W₁] [AddCommGroup W₂] [Module ℂ W₂]
variable {π₁ : Representation ℂ (GeneralLinear m F) V₁}
  {π₂ : Representation ℂ (GeneralLinear n F) V₂}
  {σ₁ : Representation ℂ (GeneralLinear m F) W₁}
  {σ₂ : Representation ℂ (GeneralLinear n F) W₂}

private def pairComponents (e₁ : π₁.Equiv σ₁) (e₂ : π₂.Equiv σ₂)
    (i : Fin 2) : (pairFamily π₁ π₂ i).IntertwiningMap (pairFamily σ₁ σ₂ i) :=
  match i with
  | 0 => e₁.toIntertwiningMap
  | 1 => e₂.toIntertwiningMap

/-- The forward map of a pair of representation equivalences, allowing a
change of universe in the two inducing spaces. -/
def pairTransport (hm : 0 < m) (hn : 0 < n) (e₁ : π₁.Equiv σ₁) (e₂ : π₂.Equiv σ₂) :
    (pairRepresentation hm hn π₁ π₂).IntertwiningMap (pairRepresentation hm hn σ₁ σ₂) :=
  FiniteTensor.externalMap (pairComponents e₁ e₂)

private theorem transport_form (hm : 0 < m) (hn : 0 < n) (e₁ : π₁.Equiv σ₁) (e₂ : π₂.Equiv σ₂)
    (ℓ₁ : V₁ →ₗ[ℂ] ℂ) (ℓ₂ : V₂ →ₗ[ℂ] ℂ) :
    (pairFunctional (ℓ₁.comp e₁.symm.toIntertwiningMap.toLinearMap)
      (ℓ₂.comp e₂.symm.toIntertwiningMap.toLinearMap)).comp (pairTransport hm hn e₁ e₂).toLinearMap =
      pairFunctional ℓ₁ ℓ₂ := by
  refine PiTensorProduct.ext (MultilinearMap.ext fun v => ?_)
  change pairFunctional _ _ (pairTransport hm hn e₁ e₂ (PiTensorProduct.tprod ℂ v)) =
    pairFunctional ℓ₁ ℓ₂ (PiTensorProduct.tprod ℂ v)
  rw [pairTransport, FiniteTensor.externalMap_tprod, pairFunctional_tprod, pairFunctional_tprod]
  change ℓ₁ (e₁.symm (e₁ (v 0))) * ℓ₂ (e₂.symm (e₂ (v 1))) = _
  exact congrArg₂ (· * ·) (congrArg ℓ₁ (e₁.toLinearEquiv.symm_apply_apply (v 0)))
    (congrArg ℓ₂ (e₂.toLinearEquiv.symm_apply_apply (v 1)))

end Langlands.Shahidi

namespace Langlands.PadicField.TopologicalData
universe uF uV uW

open Shahidi GeneralLinear HarmonicAnalysis Representation Whittaker
open private comp_mem_functionals from Langlands.Representation.Shahidi.LeviLocalCoefficientExistenceProof

variable {p : ℕ} [Fact p.Prime] {F : PadicField.{uF} p} (T : F.TopologicalData)
variable {m n : ℕ}
variable {V₁ V₂ : Type uV} {W₁ W₂ : Type uW}
  [AddCommGroup V₁] [Module ℂ V₁] [AddCommGroup V₂] [Module ℂ V₂]
  [AddCommGroup W₁] [Module ℂ W₁] [AddCommGroup W₂] [Module ℂ W₂]
variable {π₁ : Representation ℂ (GeneralLinear (m + 1) F.Carrier) V₁}
  {π₂ : Representation ℂ (GeneralLinear (n + 1) F.Carrier) V₂}
  {σ₁ : Representation ℂ (GeneralLinear (m + 1) F.Carrier) W₁}
  {σ₂ : Representation ℂ (GeneralLinear (n + 1) F.Carrier) W₂}
variable (e₁ : π₁.Equiv σ₁) (e₂ : π₂.Equiv σ₂)

local notation "pos[" k "]" => Nat.add_one_pos k
local notation "B[" m ", " n "]" => twoBlocks (m + 1) (n + 1) pos[m] pos[n]

set_option maxHeartbeats 800000 in
private theorem source_transport (s : ℂ)
    {f : GeneralLinear (m + 1 + (n + 1)) F.Carrier → PiTensorProduct ℂ (pairCarrier V₁ V₂)}
    (hf : f ∈ T.shahidiSourceFunctions π₁ π₂ s) :
    pairTransport pos[m] pos[n] e₁ e₂ ∘ f ∈ T.shahidiSourceFunctions σ₁ σ₂ s := by
  obtain ⟨f₀, rfl⟩ := hf
  let := T.topology
  let := T.generalLinearTopologicalGroup ((m + 1) + (n + 1))
  let J := pairTransport pos[m] pos[n] e₁ e₂
  let j : (T.shahidiSourceInducing pos[m] pos[n] s π₁ π₂).IntertwiningMap
      (T.shahidiSourceInducing pos[m] pos[n] s σ₁ σ₂) :=
    { toLinearMap := J.toLinearMap
      isIntertwining' := fun g => LinearMap.ext fun z => by
        change J (T.shahidiSourceInducing pos[m] pos[n] s π₁ π₂ g z) =
          T.shahidiSourceInducing pos[m] pos[n] s σ₁ σ₂ g (J z)
        rw [T.isSourceCovariance_shahidiSource pos[m] pos[n] s π₁ π₂ g z,
          T.isSourceCovariance_shahidiSource pos[m] pos[n] s σ₁ σ₂ g (J z), map_smul]
        exact congrArg (_ • ·) (J.isIntertwining _ _ (B[m, n].leviProjection F.Carrier g) z) }
  exact ⟨Induction.smoothInducedMap (B[m, n].parabolic F.Carrier) j f₀, rfl⟩

variable [MeasurableSpace F.Carrier]
variable {ψ : letI := T.topology; UnitaryAdditiveCharacter F.Carrier}
variable {μ μJ : Measure (Matrix (Fin (n + 1)) (Fin (m + 1)) F.Carrier)}
variable {μJ' : Measure (Matrix (Fin (m + 1)) (Fin (n + 1)) F.Carrier)}

include e₁ e₂ in
set_option maxHeartbeats 1800000 in
/-- Descend the value of a coefficient along equivalences of both blocks.
A pre-existing coefficient on the source supplies the nonvanishing test. -/
theorem isLeviShahidiLocalCoefficient_of_equiv
    (hσ₁ : letI := T.topology; IsSmooth σ₁) (hσ₂ : letI := T.topology; IsSmooth σ₂)
    {C C₀ : RatFunc ℂ}
    (h : T.IsLeviShahidiLocalCoefficient σ₁ σ₂ ψ μ μJ μJ' C)
    (h₀ : T.IsLeviShahidiLocalCoefficient π₁ π₂ ψ μ μJ μJ' C₀) :
    T.IsLeviShahidiLocalCoefficient π₁ π₂ ψ μ μJ μJ' C := by
  let := T.topology
  let := T.leviTopologicalGroup B[m, n]
  refine ⟨h₀.1, fun l₁ hl₁ l₂ hl₂ h₁ h₂ => ?_⟩
  let L₁ := l₁.comp e₁.symm.toIntertwiningMap.toLinearMap
  let L₂ := l₂.comp e₂.symm.toIntertwiningMap.toLinearMap
  have hL₁ : L₁ ≠ 0 := by
    intro hz
    apply h₁
    ext v
    have hv := LinearMap.congr_fun hz (e₁ v)
    change l₁ (e₁.symm (e₁ v)) = 0 at hv
    simpa using hv
  have hL₂ : L₂ ≠ 0 := by
    intro hz
    apply h₂
    ext v
    have hv := LinearMap.congr_fun hz (e₂ v)
    change l₂ (e₂.symm (e₂ v)) = 0 at hv
    simpa using hv
  have H := h.2 L₁ (comp_mem_functionals ⟨l₁, hl₁⟩ e₁.symm.toIntertwiningMap)
    L₂ (comp_mem_functionals ⟨l₂, hl₂⟩ e₂.symm.toIntertwiningMap) hL₁ hL₂
  have H₀ := h₀.2 l₁ hl₁ l₂ hl₂ h₁ h₂
  unfold IsLeviShahidiLocalCoefficientFor at H H₀ ⊢
  rw [← transport_form pos[m] pos[n] e₁ e₂ l₁ l₂] at H₀ ⊢
  exact H.pullback (T.leviCompactOpenCofinal B[m, n]) (isSmooth_pairRepresentation pos[m] pos[n] hσ₁ hσ₂)
    (pairTransport pos[m] pos[n] e₁ e₂) (fun s _ hf => T.source_transport e₁ e₂ s hf) H₀

end Langlands.PadicField.TopologicalData
