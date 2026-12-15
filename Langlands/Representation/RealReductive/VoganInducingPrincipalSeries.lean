import Langlands.Representation.RealReductive.VoganStagedInduction
import Langlands.Representation.RealReductive.MinimalParabolicZeroLeviCompact
import Langlands.Representation.RealReductive.CartanConjugateCompact

/-! # The inducing principal series of theta-stable data -/

set_option autoImplicit false
noncomputable section

namespace Langlands.RealReductive

open Langlands.Archimedean.HarishChandraPair

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v w

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] {R : RealReductiveGroup A G}

namespace HilbertRepresentation

variable (χ : G →* ℂˣ) (hχ : Continuous χ)

omit [IsTopologicalGroup G] in
theorem isIrreducible_ofCharacter : (ofCharacter χ hχ).IsIrreducible := by
  refine ⟨inferInstanceAs (Nontrivial ℂ), fun W _ _ => ?_⟩
  exact IsSimpleOrder.eq_bot_or_eq_top (show Submodule ℂ ℂ from W)

omit [IsTopologicalGroup G] in
theorem isUnitary_ofCharacter [CompactSpace G] : (ofCharacter χ hχ).IsUnitary := by
  intro g x y
  let L : ℂ →ₗᵢ[ℂ] ℂ :=
    { toLinearMap := (χ g : ℂ) • LinearMap.id
      norm_map' := fun a => by
        change ‖(χ g : ℂ) • a‖ = ‖a‖
        rw [norm_smul, RealReductiveGroup.norm_eq_one_of_compactSpace χ hχ, one_mul] }
  exact L.inner_map_map x y

end HilbertRepresentation

namespace VoganCharacterData.HasThetaStableData

variable {γ : VoganCharacterData R} {Q : VoganThetaParabolic R}
  {P : ParabolicPair Q.levi.group} {δ : P.zeroLeviSubgroup →* ℂˣ} {ν : P.ComplexDual}
  (h : γ.HasThetaStableData Q P δ ν)

include h in
theorem isMinimal : P.IsMinimal := by
  intro X hX hx hc
  exact h.2.2.1 ⟨X, hX⟩ hx (fun H hH => (hc H hH).symm)

include h in
theorem continuous_character : Continuous δ := h.2.2.2.2.2.1

include h in
theorem nonpositive (α : Module.Dual ℝ P.splitPart) (ha : α ∈ P.positiveRoots) :
    ∀ H, P.IsTraceDual α H → (ν H).re ≤ 0 := (h.2.2.2.2.2.2.2.1 α ha).2

/-- The actual character line and split exponent as minimal principal series data. -/
def minimalPrincipalSeriesData : MinimalPrincipalSeriesData.{u,v,0} P where
  inducing := HilbertRepresentation.ofCharacter δ h.continuous_character
  exponent := ν
  irreducible := HilbertRepresentation.isIrreducible_ofCharacter δ h.continuous_character
  unitary := by
    let := P.compactSpace_zeroLeviSubgroup h.isMinimal
    exact HilbertRepresentation.isUnitary_ofCharacter δ h.continuous_character
  finiteDimensional := inferInstanceAs (FiniteDimensional ℂ ℂ)

include h in
theorem exists_isInducingPrincipalSeriesDecomposition (hQ : Q.levi.group.IsInnerType) :
    ∃ (n : ℕ) (W : ModuleRep.{v,u,max u v w} Q.levi.group.harishChandraPair)
      (pieces : Fin n → ModuleRep.{v,u,max u v w} Q.levi.group.harishChandraPair),
      γ.IsInducingPrincipalSeriesDecomposition Q P δ ν W pieces := by
  let d := h.minimalPrincipalSeriesData
  obtain ⟨n, W, pieces, hdecomp⟩ := ParabolicPair.exists_isStagedInductionDecomposition.{u,v,0,w}
    P d.inducing ν h.nonpositive hQ d.irreducible d.unitary
  exact ⟨n, W, pieces, h, h.continuous_character, hdecomp⟩

end VoganCharacterData.HasThetaStableData
end Langlands.RealReductive
