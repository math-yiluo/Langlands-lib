import Langlands.Endoscopy.GenericIntertwining.BlockChamber
import Langlands.Endoscopy.GenericIntertwining.BlockOrder
import Langlands.Representation.NormalizedIntertwining.CocycleIntegral

/-! # Composition of the GL chamber identities -/

noncomputable section

set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2500000

namespace Langlands.Endoscopy.GenericIntertwining.BlockLine

open GeneralLinear NormalizedIntertwining HarmonicAnalysis _root_.Polynomial
open BlockModels Whittaker MeasureTheory

universe u v

/-- Read both indices of a table in the order before the first permutation. -/
def pullPairs {m : ℕ} {A : Type*} (σ : Equiv.Perm (Fin m)) (L : Fin m → Fin m → A)
    (i j : Fin m) : A := L (σ⁻¹ i) (σ⁻¹ j)

section Order

variable {m : ℕ} {σ τ : Equiv.Perm (Fin m)}
    (hlen : permutationInversionCount m (τ * σ) =
      permutationInversionCount m τ + permutationInversionCount m σ)

include hlen

theorem split_inversions (P : Fin m × Fin m → Prop) :
    (∀ a ∈ permutationInversions m (τ * σ), P a) ↔
    (∀ a ∈ permutationInversions m σ, P a) ∧
    (∀ a ∈ permutationInversions m τ, P (permutationOnPairs σ.symm a)) := by
  rw [(permutationInversions_mul_of_length_additive τ σ hlen).1]
  simp only [Finset.forall_mem_union, Finset.forall_mem_map, Equiv.toEmbedding_apply]

theorem prod_inversions (C : Fin m × Fin m → ℂ) :
    (∏ a ∈ permutationInversions m (τ * σ), C a) =
    (∏ a ∈ permutationInversions m σ, C a) *
      ∏ a ∈ permutationInversions m τ, C (permutationOnPairs σ.symm a) := by
  obtain ⟨he, hd⟩ := permutationInversions_mul_of_length_additive τ σ hlen
  rw [he, Finset.prod_union hd, Finset.prod_map]
  rfl

end Order

variable {p : ℕ} [Fact p.Prime] {F : PadicField.{u} p}
attribute [local instance] fieldTopology fieldValuativeRel fieldLocal fieldTopologicalRing fieldT2
  glLocallyCompact glNonarchimedean

local instance : MeasurableSpace F.Carrier := borel _
local instance : BorelSpace F.Carrier := ⟨rfl⟩
local instance : SecondCountableTopology F.Carrier :=
  LocalFieldTopology.secondCountableTopology F.Carrier
local instance (n : ℕ) : MeasurableSpace (GeneralLinear n F.Carrier) := borel _
local instance (n : ℕ) : BorelSpace (GeneralLinear n F.Carrier) := ⟨rfl⟩

variable {N : ℕ} {B : BlockShape N} {ψ : UnitaryAdditiveCharacter F.Carrier}
    {ν : LocalFactor.PadicAbelian.SelfDualHaar F.canonicalTopologicalData ψ}
    {π : Blocks.{u,max u v} F.canonicalTopologicalData B} {w : Equiv.Perm (Fin B.length)}

local notation "T₀" => F.canonicalTopologicalData
local notation "U₀" => upperUnipotent N F.Carrier
local notation "χ₀" => entrywiseCharacter ψ.complex N
variable {σ τ : Equiv.Perm (Fin B.length)} {L D : Fin B.length → Fin B.length → ℂ[X]}
    {e : Fin B.length → Fin B.length → ℂˣ × ℤ}

/-- Whittaker functionals indexed by the full unramified parameter. -/
abbrev Functionals (ψ : UnitaryAdditiveCharacter F.Carrier) (π : Blocks.{u,max u v} T₀ B) :=
  ∀ s, functionals U₀ (entrywiseCharacter ψ.complex N) ((standard F B).ind (leviAction F B π s))

/-- The unnormalized identity uses only the scalar tables, not presentations
of any family of operators. -/
def IntegralComparison (ν : LocalFactor.PadicAbelian.SelfDualHaar T₀ ψ)
    (w : Equiv.Perm (Fin B.length)) (π : Blocks.{u,max u v} T₀ B)
    (L D : Fin B.length → Fin B.length → ℂ[X]) (e : Fin B.length → Fin B.length → ℂˣ × ℤ)
    (Ω : Functionals.{u,v} ψ π) (Ω' : Functionals.{u,v} ψ (permutedBlocks w π)) : Prop :=
  ∃ c : ℝ, ∀ s, Chamber w c s →
    ∀ J : InducedMap T₀ B π s (permutedBlocks w π) (permutedParameter w s),
      IsIntertwiningIntegral ν.val.measure w π s J →
      ∀ f : induced T₀ B π s,
        (∏ a ∈ permutationInversions B.length w, pairGamma F L D e s a) *
          (Ω' (permutedParameter w s)).val (source F (permutedShape B w) (permutedBlocks w π)
            (permutedParameter w s) (J f)) = (Ω s).val (source F B π s f)

private theorem integral_exists (ν : LocalFactor.PadicAbelian.SelfDualHaar T₀ ψ)
    (w : Equiv.Perm (Fin B.length)) (hπ : ∀ i, (π i).representation.IsIrreducible ∧
      F.canonicalTopologicalData.IsTempered (π i).representation) :
    ∃ c : ℝ, ∀ s, Chamber w c s →
      ∃ J : InducedMap T₀ B π s (permutedBlocks w π) (permutedParameter w s),
        IsIntertwiningIntegral ν.val.measure w π s J := by
  obtain ⟨X, _⟩ := Operators.exists_of_tempered.{u,v} ν w hπ
  obtain ⟨c, hc⟩ := X.presentation.integral
  exact ⟨c, fun s hs => ⟨_, (hc s hs).2⟩⟩

/-- In a length-additive product, first apply the equation for the right
factor and then the one for the left factor with the transported tables. -/
theorem IntegralComparison.mul
    (hlen : permutationInversionCount B.length (τ * σ) =
      permutationInversionCount B.length τ + permutationInversionCount B.length σ)
    (hπ : ∀ i, (π i).representation.IsIrreducible ∧
      F.canonicalTopologicalData.IsTempered (π i).representation)
    {Ω : Functionals.{u,v} ψ π} {Ω' : Functionals.{u,v} ψ (permutedBlocks σ π)}
    {Ω'' : Functionals.{u,v} ψ (permutedBlocks (τ * σ) π)}
    (h₁ : IntegralComparison.{u,v} ν σ π L D e Ω Ω')
    (h₂ : IntegralComparison.{u,v} (B := permutedShape B σ) ν τ (permutedBlocks σ π)
      (pullPairs σ L) (pullPairs σ D) (pullPairs σ e) Ω' Ω'') :
    IntegralComparison.{u,v} ν (τ * σ) π L D e Ω Ω'' := by
  obtain ⟨c₁, hc₁⟩ := h₁
  obtain ⟨c₂, hc₂⟩ := h₂
  obtain ⟨b₁, hb₁⟩ := integral_exists.{u,v} (π := π) ν σ hπ
  obtain ⟨b₂, hb₂⟩ := integral_exists.{u,v} (B := permutedShape B σ) (π := permutedBlocks σ π) ν τ (fun i => hπ (σ⁻¹ i))
  let C := max (max c₁ b₁) (max c₂ b₂)
  refine ⟨C, fun s hs J hJ f => ?_⟩
  obtain ⟨h₁, h₂⟩ := (split_inversions hlen (fun a => C < (s a.1 - s a.2).re)).mp hs
  have hs₁ : Chamber σ (max c₁ b₁) s := Chamber.mono h₁ (le_max_left _ _)
  have hs₂ : Chamber τ (max c₂ b₂) (permutedParameter σ s) :=
    Chamber.mono (show Chamber τ C (permutedParameter σ s) from h₂) (le_max_right _ _)
  obtain ⟨J₁, hJ₁⟩ := hb₁ _ (hs₁.mono (le_max_right _ _))
  obtain ⟨J₂, hJ₂⟩ := hb₂ _ (hs₂.mono (le_max_right _ _))
  have hc : (permutationInversions B.length (τ * σ)).card =
      (permutationInversions B.length σ).card + (permutationInversions B.length τ).card := by
    rw [← permutationInversionCount_eq_card_permutationInversions,
      ← permutationInversionCount_eq_card_permutationInversions,
      ← permutationInversionCount_eq_card_permutationInversions, hlen, add_comm]
  have hj := integralCocycle.{u,v} p F ψ ν N B π
    (fun i => ⟨(hπ i).1, (hπ i).2.isAdmissible⟩) σ τ hc s J₁ J₂ J hJ₁ hJ₂ hJ
  have hfirst := hc₁ s (hs₁.mono (le_max_left _ _)) J₁ hJ₁ f
  have hsecond := hc₂ _ (hs₂.mono (le_max_left _ _)) J₂ hJ₂ (J₁ f)
  rw [prod_inversions hlen, mul_assoc, ← hj]
  exact (congrArg (fun x => (∏ a ∈ permutationInversions B.length σ, pairGamma F L D e s a) * x)
    hsecond).trans hfirst

end Langlands.Endoscopy.GenericIntertwining.BlockLine
