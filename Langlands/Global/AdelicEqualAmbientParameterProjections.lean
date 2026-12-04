import Langlands.Global.ArthurParabolicSpaces
import Langlands.GroupScheme.Rational.ArthurRelativeCombinatorics
import Langlands.Representation.Exponents.MaximalLeviExponentTransport

/-! # Projections from the parameter locus with equal ambient components -/

noncomputable section

open CategoryTheory AlgebraicGeometry Set
open scoped CategoryTheory.MonObj

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Global

open GroupScheme GroupScheme.RealTorusSpace AdelicGroupPoints ArthurParabolicSpaces

section Parameters

variable {F : Type} [Field F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom]
  {T : CommGroupScheme (Spec (CommRingCat.of F))}
  (i : T.toGrp ⟶ G) (ν : cocharacterLattice T)
  (hG : IsConnectedReductive G) (hi : IsMaximalSplitTorus i)
  (S₁ S₂ : Set (characterLattice T))
  {n₁ n₂ : ℕ}
  (e₁ : (Fin n₁ → ℝ) ≃ₗ[ℝ] RealCharacterParameter F (Standard.parabolicScheme i ν S₁))
  (e₂ : (Fin n₂ → ℝ) ≃ₗ[ℝ] RealCharacterParameter F (Standard.parabolicScheme i ν S₂))

local notation "X₁" => (Fin n₁ → ℝ)
local notation "X₂" => (Fin n₂ → ℝ)

/-- In the two parameter charts, the subspace on which the ambient components agree. -/
def equalAmbientParameterSubmodule : Submodule ℝ (X₁ × X₂) :=
  (relativeRootSpanReal i).comap
    ((restrictToTorus F i ν S₁).comp (e₁.toLinearMap.comp (LinearMap.fst ℝ X₁ X₂)) -
      (restrictToTorus F i ν S₂).comp (e₂.toLinearMap.comp (LinearMap.snd ℝ X₁ X₂)))

local notation "Y" => equalAmbientParameterSubmodule i ν S₁ S₂ e₁ e₂

include hG hi in
private theorem exists_matchingAmbientComponent {S S' : Set (characterLattice T)}
    (x : RealCharacterParameter F (Standard.parabolicScheme i ν S)) :
    ∃ x' : RealCharacterParameter F (Standard.parabolicScheme i ν S'),
      restrictToTorus F i ν S x - restrictToTorus F i ν S' x' ∈ relativeRootSpanReal i := by
  let z := restrictToTorus F i ν S x
  obtain ⟨χ, hχ⟩ := ArthurRelative.sub_toRootSpan_mem hG hi z
  refine ⟨rationalCharacterRestrictReal (Standard.parabolicHom i ν S') χ, ?_⟩
  change z - rationalCharacterRestrictReal (torusToParabolic F i ν S')
    (rationalCharacterRestrictReal (Standard.parabolicHom i ν S') χ) ∈ relativeRootSpanReal i
  rw [rationalCharacterRestrictReal_comp_apply, torusToParabolic_comp, hχ, sub_sub_cancel]
  exact (ArthurRelative.toRootSpan hG hi z).2

/-- Relative density of pairs in open dense one-sided parameter sets. -/
def EqualAmbientParameterProjectionsStatement : Prop :=
  have := hG
  have := hi
  ∀ (U₁ : Set X₁) (U₂ : Set X₂), IsOpen U₁ → Dense U₁ → IsOpen U₂ → Dense U₂ →
    Dense (Subtype.val ⁻¹' (U₁ ×ˢ U₂) : Set Y)

theorem dense_restrict_equalAmbientParameterProduct :
    EqualAmbientParameterProjectionsStatement i ν hG hi S₁ S₂ e₁ e₂ := by
  intro U₁ U₂ _ hU₁ hU₂ hU'₂
  let p₁ := (LinearMap.fst ℝ X₁ X₂).domRestrict Y
  let p₂ := (LinearMap.snd ℝ X₁ X₂).domRestrict Y
  have hp₁ : Function.Surjective p₁ := by
    intro x
    obtain ⟨z, hz⟩ := exists_matchingAmbientComponent i ν hG hi (S' := S₂) (e₁ x)
    refine ⟨⟨(x, e₂.symm z), ?_⟩, rfl⟩
    change restrictToTorus F i ν S₁ (e₁ x) -
      restrictToTorus F i ν S₂ (e₂ (e₂.symm z)) ∈ relativeRootSpanReal i
    rwa [e₂.apply_symm_apply]
  have hp₂ : Function.Surjective p₂ := by
    intro x
    obtain ⟨z, hz⟩ := exists_matchingAmbientComponent i ν hG hi (S' := S₁) (e₂ x)
    refine ⟨⟨(e₁.symm z, x), ?_⟩, rfl⟩
    change restrictToTorus F i ν S₁ (e₁ (e₁.symm z)) -
      restrictToTorus F i ν S₂ (e₂ x) ∈ relativeRootSpanReal i
    rw [e₁.apply_symm_apply, ← neg_sub]
    exact (relativeRootSpanReal i).neg_mem hz
  exact (hU₁.preimage (p₁.isOpenMap_of_finiteDimensional hp₁)).inter_of_isOpen_right
    (hU'₂.preimage (p₂.isOpenMap_of_finiteDimensional hp₂))
    (hU₂.preimage p₂.continuous_of_finiteDimensional)

end Parameters

end Langlands.Global
