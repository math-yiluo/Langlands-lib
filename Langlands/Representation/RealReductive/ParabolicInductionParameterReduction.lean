import Langlands.Representation.RealReductive.ParabolicInductionParameterReductionStatement
import Langlands.Representation.RealReductive.ParabolicParameterComparison

/-! # Proof of the induction parameter formula on a Cartan sum -/

set_option autoImplicit false

noncomputable section

open Langlands.Algebra Langlands.Algebra.HarishChandra

universe u v w

namespace Langlands.RealReductive

/-- The parameter formula is obtained by projection to the Levi center and
specialization of the split factor. -/
theorem parabolicInductionParameterReduction :
    ParabolicInductionParameterReductionStatement.{u, v, w} := by
  intro hz hs 𝔸 _ _ _ _ _ G _ _ _ R P hR T H e he
  dsimp only
  intro hHC σ Λσ χσ hχσ hσ ν
  have hC : IsSplitCartan (complexifiedLieSubalgebra H) := hHC
  obtain ⟨B⟩ := hC.nonempty_weightBasis
  obtain ⟨p, hp⟩ := P.exists_centerProjection B (P.cartanRegularElement e)
    (P.cartanRegularElement_coe e he)
  let χ := (χσ.comp (P.leviCenterSpecialization hz ν)).comp p
  refine ⟨P.inductionParameter e Λσ ν, χ, fun a t => P.inductionParameter_apply e Λσ ν a t,
    P.isHarishChandraParameter_of_centerProjection e hz he ν hχσ B p hp, ?_⟩
  exact ParabolicPair.hasInfinitesimalCharacterOnHarishChandraModule_of_centerProjection
    hs hz hR hσ p hp

end Langlands.RealReductive
