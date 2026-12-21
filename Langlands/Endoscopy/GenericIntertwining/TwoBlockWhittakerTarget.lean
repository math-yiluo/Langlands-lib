import Langlands.Endoscopy.GenericIntertwining.TwoBlockWhittakerComparison

/-! # Multiplicity one for the exchanged two-block Jacquet functional -/

noncomputable section

namespace Langlands.Endoscopy.GenericIntertwining

open GeneralLinear NormalizedIntertwining Whittaker HarmonicAnalysis BlockModels

universe u w

section Padic

variable {p : ℕ} [Fact p.Prime] {F : PadicField.{u} p}

local notation "T₀" => F.canonicalTopologicalData

attribute [local instance] fieldTopology fieldValuativeRel fieldLocal fieldTopologicalRing fieldT2
  glLocallyCompact glNonarchimedean

local instance : SecondCountableTopology F.Carrier :=
  LocalFieldTopology.secondCountableTopology F.Carrier

variable {m n : ℕ} (π₀ : SmoothRep.{0, u, w} ℂ (GeneralLinear (m + 1) F.Carrier))
    (π₁ : SmoothRep.{0, u, w} ℂ (GeneralLinear (n + 1) F.Carrier))

local notation "B₀" => Shahidi.twoBlocks (m + 1) (n + 1) (Nat.succ_pos m) (Nat.succ_pos n)
local notation "π" => Classification.twoBlockFactors (Nat.succ_pos m) (Nat.succ_pos n) π₀ π₁
local notation "τ" => Equiv.swap (0 : Fin 2) 1

/-- A functional composed with an equivalence of representations inherits an eigenvalue
relation along the equivalence. The instance arguments are implicit so that they are read off
from the equivalence. -/
theorem functional_equiv_eigen {G V W : Type*} [Monoid G]
    {iV : AddCommMonoid V} {mV : Module ℂ V} {iW : AddCommMonoid W} {mW : Module ℂ W}
    {ρ : Representation ℂ G V} {σ : Representation ℂ G W} (e : ρ.Equiv σ) (ℓ : W →ₗ[ℂ] ℂ)
    (g : G) (c : ℂ) (v : V) (h : ℓ (σ g (e v)) = c * ℓ (e v)) :
    ℓ (e (ρ g v)) = c * ℓ (e v) := by
  have h' := LinearMap.congr_fun (e.toIntertwiningMap.isIntertwining' g) v
  rw [LinearMap.comp_apply, LinearMap.comp_apply] at h'
  change ℓ (e.toIntertwiningMap.toLinearMap (ρ g v)) =
    c * ℓ (e.toIntertwiningMap.toLinearMap v)
  rw [h']
  exact h

set_option maxHeartbeats 2000000 in
/-- The source map of the exchanged shape transports the Whittaker property along the rank
swap. -/
theorem source_swapRank_upperUnipotent (ψ : UnitaryAdditiveCharacter F.Carrier)
    (s : Fin 2 → ℂ)
    (Ω' : functionals (upperUnipotent (m + 1 + (n + 1)) F.Carrier)
      (entrywiseCharacter ψ.complex (m + 1 + (n + 1)))
      ((standard F (permutedShape B₀ τ)).ind (leviAction F (permutedShape B₀ τ)
        (permutedBlocks (T := T₀) (B := B₀) τ π) (permutedParameter (B := B₀) τ s))))
    (u : upperUnipotent (n + 1 + m + 1) F.Carrier)
    (v : induced T₀ (permutedShape B₀ τ) (permutedBlocks (T := T₀) (B := B₀) τ π)
      (permutedParameter (B := B₀) τ s)) :
    Ω'.val (source F (permutedShape B₀ τ) (permutedBlocks (T := T₀) (B := B₀) τ π)
        (permutedParameter (B := B₀) τ s)
        ((induced T₀ (permutedShape B₀ τ) (permutedBlocks (T := T₀) (B := B₀) τ π)
          (permutedParameter (B := B₀) τ s)).representation
            (Shahidi.swapRank (m + 1) (n + 1) F.Carrier
              (u : GeneralLinear (n + 1 + (m + 1)) F.Carrier)) v)) =
      (standardCharacter ψ (n + 1 + m) u : ℂ) *
        Ω'.val (source F (permutedShape B₀ τ) (permutedBlocks (T := T₀) (B := B₀) τ π)
          (permutedParameter (B := B₀) τ s) v) := by
  have hu : Shahidi.swapRank (m + 1) (n + 1) F.Carrier
      (u : GeneralLinear (n + 1 + (m + 1)) F.Carrier) ∈
        upperUnipotent (m + 1 + (n + 1)) F.Carrier :=
    Shahidi.swapRank_mem_upperUnipotent (m + 1) (n + 1) F.Carrier u.property
  have h2 := Ω'.property ⟨_, hu⟩
    (source F (permutedShape B₀ τ) (permutedBlocks (T := T₀) (B := B₀) τ π)
      (permutedParameter (B := B₀) τ s) v)
  have h5 := entrywiseCharacter_swapRank (a := m) (b := n) ψ u hu
  exact functional_equiv_eigen (source F (permutedShape B₀ τ)
    (permutedBlocks (T := T₀) (B := B₀) τ π) (permutedParameter (B := B₀) τ s)) Ω'.val
    (Shahidi.swapRank (m + 1) (n + 1) F.Carrier
      (u : GeneralLinear (n + 1 + (m + 1)) F.Carrier)) _ v
    (h2.trans (congrArg (fun c : ℂ => c * Ω'.val (source F (permutedShape B₀ τ)
      (permutedBlocks (T := T₀) (B := B₀) τ π) (permutedParameter (B := B₀) τ s) v)) h5))

set_option maxHeartbeats 2000000 in
/-- Multiplicity one on the target side: a Whittaker functional of the BlockModels induction
of the exchanged shape is a multiple of the transported Shahidi Jacquet functional of the
exchanged pair. -/
theorem target_eq_mul_leviTargetFunctional (ψ : UnitaryAdditiveCharacter F.Carrier)
    (J' : ∀ z : ℂ, glFunctionals ψ (n + 1 + m)
      (F.canonicalTopologicalData.shahidiSource (Nat.succ_pos n) (Nat.succ_pos m) z
        π₁.representation π₀.representation))
    (s : Fin 2 → ℂ)
    (hW' : RankinSelberg.IsOfWhittakerType (n + 1 + m) (standardCharacter ψ (n + 1 + m))
      (twoBlockInduced F n m
        (F.canonicalTopologicalData.shahidiTwistedPair (-(s 0 - s 1)) π₁.representation
          π₀.representation 0)
        (F.canonicalTopologicalData.shahidiTwistedPair (-(s 0 - s 1)) π₁.representation
          π₀.representation 1)))
    (hJ' : (J' (-(s 0 - s 1))).val ≠ 0)
    (Ω' : functionals (upperUnipotent (m + 1 + (n + 1)) F.Carrier)
      (entrywiseCharacter ψ.complex (m + 1 + (n + 1)))
      ((standard F (permutedShape B₀ τ)).ind (leviAction F (permutedShape B₀ τ)
        (permutedBlocks (T := T₀) (B := B₀) τ π) (permutedParameter (B := B₀) τ s)))) :
    ∃ κ : ℂ, ∀ f : induced T₀ (permutedShape B₀ τ) (permutedBlocks (T := T₀) (B := B₀) τ π)
        (permutedParameter (B := B₀) τ s),
      Ω'.val (source F (permutedShape B₀ τ) (permutedBlocks (T := T₀) (B := B₀) τ π)
          (permutedParameter (B := B₀) τ s) f) =
        κ * leviTargetFunctional π₀ π₁ ψ J' s f := by
  have hW'' : RankinSelberg.IsOfWhittakerType (n + 1 + m) (standardCharacter ψ (n + 1 + m))
      (F.canonicalTopologicalData.shahidiSource (Nat.succ_pos n) (Nat.succ_pos m) (-(s 0 - s 1))
        π₁.representation π₀.representation) := hW'
  let σ : upperUnipotent (n + 1 + m + 1) F.Carrier →
      induced T₀ (permutedShape B₀ τ) (permutedBlocks (T := T₀) (B := B₀) τ π)
        (permutedParameter (B := B₀) τ s) →
      induced T₀ (permutedShape B₀ τ) (permutedBlocks (T := T₀) (B := B₀) τ π)
        (permutedParameter (B := B₀) τ s) :=
    fun u v => (induced T₀ (permutedShape B₀ τ) (permutedBlocks (T := T₀) (B := B₀) τ π)
      (permutedParameter (B := B₀) τ s)).representation
        (Shahidi.swapRank (m + 1) (n + 1) F.Carrier
          (u : GeneralLinear (n + 1 + (m + 1)) F.Carrier)) v
  have hΨ : ∀ u v, balancedTargetChart π₀ π₁ s (σ u v) =
      F.canonicalTopologicalData.shahidiSource (Nat.succ_pos n) (Nat.succ_pos m) (-(s 0 - s 1))
        π₁.representation π₀.representation (u : GeneralLinear _ F.Carrier)
        (balancedTargetChart π₀ π₁ s v) :=
    fun u v => balancedTargetChart_upperUnipotent π₀ π₁ s u u.property v
  let ℓ : induced T₀ (permutedShape B₀ τ) (permutedBlocks (T := T₀) (B := B₀) τ π)
      (permutedParameter (B := B₀) τ s) →ₗ[ℂ] ℂ :=
    Ω'.val ∘ₗ (source F (permutedShape B₀ τ) (permutedBlocks (T := T₀) (B := B₀) τ π)
      (permutedParameter (B := B₀) τ s)).toLinearMap
  have hℓ : ∀ u v, ℓ (σ u v) = (standardCharacter ψ (n + 1 + m) u : ℂ) * ℓ v :=
    fun u v => source_swapRank_upperUnipotent π₀ π₁ ψ s Ω' u v
  obtain ⟨κ, hκ⟩ := exists_eq_mul_of_isOfWhittakerType hW'' (J' (-(s 0 - s 1))) hJ'
    (balancedTargetChart π₀ π₁ s) σ hΨ ℓ hℓ
  exact ⟨κ, fun f => hκ f⟩

end Padic

end Langlands.Endoscopy.GenericIntertwining
